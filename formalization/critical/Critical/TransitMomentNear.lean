import Critical.TransitMomentReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


variable {R : ℝ} {n : ℕ}

def SiteAlarms (s : Gauge W φ m B A) (J R : ℝ) : Prop :=
  ∀ {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
    w ∈ Plate β J A → s.BeforeShot w y (2*R) → (∀ᶠ u in 𝓝 w, s.Room u) →
    y ≤ -β*(-w.1) → h.Activation (s.grid.firstFace y) (Real.exp ((12/5)*y))

/-- The mask bound at a limiting parameter only has to hold at those
grid indices attained by sites arbitrarily close to it. On each index
the earlier of two observations is sufficient. -/
theorem SiteAlarms.near (ht : s.SiteAlarms J R)
    (hc : Covered W φ m B J R N) (hn : N ≤ A)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∀ᶠ u in 𝓝 w, ∀ L, Site W φ m B J R N L n u →
      s.Shot (-β*L) → ∀ h : s.Room w,
        h.Activation (s.grid.firstFace (-β*L)) (Real.exp ((12/5)*(-β*L))) := by
  let T (u : Input) (i : Fin (s.grid.k+1)) :=
    ∃ L, Site W φ m B J R N L n u ∧ s.Shot (-β*L) ∧ s.grid.firstFace (-β*L) = i.val
  have hh : ∀ᶠ u in 𝓝 w, ∀ i, T u i → ∃ᶠ v in 𝓝 w, T v i := by
    refine eventually_all.mpr ?_
    intro i
    by_cases h : ∃ᶠ v in 𝓝 w, T v i
    · exact .of_forall fun _ _ => h
    exact (not_frequently.mp h).mono fun _ hv hu => (hv hu).elim
  filter_upwards [hh] with u hu L hL p h
  have hf := hu ⟨_,Nat.lt_succ.mpr p.bound⟩ ⟨L,hL,p,rfl⟩
  refine h.activation_limit p.bound (Real.exp_pos _).le ?_
  refine (hf.and_eventually (eventually_eventually_nhds.mpr hw)).mono ?_
  rintro v ⟨⟨M,hM,p',hm⟩,hv⟩
  have hk : s.grid.firstFace (-β*M) = s.grid.firstFace (-β*L) := hm
  let g := hv.self_of_nhds
  refine ⟨g,?_⟩
  have hh' : v ∈ Plate β J A := by rw [ha];exact hM.plate hc.positive
  have htop : -β*M ≤ -β*(-v.1) := mul_le_mul_of_nonpos_left hM.top (neg_nonpos.mpr q.beta.le)
  have hc' : s.BeforeShot v (-β*M) (2*R) := by
    intro j hj y hy hy'
    exact (s.before_site hc hn he ha hM j hj y hy hy').trans (by linarith only [hc.large])
  rcases le_total (-β*L) (-β*M) with hl | hl
  · have hb : s.BeforeShot v (-β*L) (2*R) :=
      fun j hj t h ht => hc' j hj t h (ht.trans_le hl)
    exact ht p g hh' hb hv (hl.trans htop)
  have hr := ht p' g hh' hc' hv htop
  rw [hk] at hr
  intro l hl' i
  exact (hr l hl' i).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by norm_num)))

end Gauge
end Critical.Shield.Method.Vary
