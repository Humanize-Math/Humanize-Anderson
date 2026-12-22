import Critical.StripThrough
import Mathlib.Topology.Connected.Clopen

/-! Continuation on one parameter interval. At a proposed exit all
tests need to improve only under the closed bounds up to that time.
The tests may form an arbitrary compact family. -/
noncomputable section
namespace Critical.Trajectory

open Set Filter Topology
set_option maxHeartbeats 260000

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

omit [CompactSpace Y] in
theorem closed_tests (f : X × Y → ℝ) (hf : Continuous f) :
    IsClosed {x | ∀ y, f (x,y) ≤ 0} := by
  rw [setOf_forall]
  exact isClosed_iInter fun y => isClosed_le
    (hf.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem open_tests (f : X × Y → ℝ) (hf : Continuous f) :
    IsOpen {x | ∀ y, f (x,y) < 0} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have hh := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x y => f (x,y) < 0) (fun y _ =>
      hf.continuousAt.eventually (gt_mem_nhds (hx y)))
  exact hh.mono fun _ h y => h y (mem_univ _)

theorem no_exit [PreconnectedSpace X] (f : X × Y → ℝ) (hf : Continuous f)
    (x₀ : X) (h₀ : ∀ y, f (x₀,y) ≤ 0)
    (h : ∀ x, (∀ y, f (x,y) ≤ 0) → ∀ y, f (x,y) < 0) :
    ∀ x y, f (x,y) < 0 := by
  have he : {x | ∀ y, f (x,y) ≤ 0} = {x | ∀ y, f (x,y) < 0} :=
    Set.ext fun x => ⟨h x,fun hh y => (hh y).le⟩
  have hc : IsClopen {x | ∀ y, f (x,y) ≤ 0} :=
    ⟨closed_tests f hf,he.symm ▸ open_tests f hf⟩
  have hn : {x | ∀ y, f (x,y) ≤ 0} ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨x₀,h₀⟩
  exact fun x => h x (show x ∈ {x | ∀ y, f (x,y) ≤ 0} by
    rw [(isClopen_iff.mp hc).resolve_left hn]; exact mem_univ _)

variable {a b : ℝ}

theorem no_exit_before (hab : a ≤ b) (f : ℝ × Y → ℝ)
    (hc : ContinuousOn f (Icc a b ×ˢ univ))
    (h₀ : ∀ y, f (a,y) ≤ 0)
    (h : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ∀ y, f (u,y) ≤ 0) → ∀ y, f (t,y) < 0) :
    ∀ t ∈ Icc a b, ∀ y, f (t,y) < 0 := by
  let T := Icc a b
  let g (z : T × T × Y) := f (min (z.1:ℝ) (z.2.1:ℝ),z.2.2)
  have he (x t : T) : min (x:ℝ) (t:ℝ) ∈ T :=
    ⟨le_min x.property.1 t.property.1,(min_le_left _ _).trans x.property.2⟩
  have hg : Continuous g := hc.comp_continuous
    (show Continuous (fun z : T × T × Y => (min (z.1:ℝ) (z.2.1:ℝ),z.2.2)) by fun_prop)
    (fun z => ⟨he _ _,mem_univ _⟩)
  let t₀ : T := ⟨a,left_mem_Icc.mpr hab⟩
  have hs : ∀ y, g (t₀,y) ≤ 0 := by
    intro y
    simpa only [g,t₀,min_eq_left y.1.property.1] using h₀ y.2
  have hu : ∀ t, (∀ y, g (t,y) ≤ 0) → ∀ y, g (t,y) < 0 := by
    intro t ht y
    apply h _ (he t y.1) _ y.2
    intro u hu z
    have hu' := hu.2.trans (min_le_left _ _)
    let w : T := ⟨u,hu.1,hu'.trans t.property.2⟩
    simpa only [g,w,min_eq_right hu'] using ht (w,z)
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  have hr := no_exit g hg t₀ hs hu
  intro t ht y
  let w : T := ⟨t,ht⟩
  simpa only [g,w,min_self] using hr w (w,y)

end Critical.Trajectory
