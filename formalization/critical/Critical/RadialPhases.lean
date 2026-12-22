import Critical.MeterAmplitude
import Critical.RadialTests
import Critical.RadialUpdate

/-! Continuity survives the entire mesh of inserted corrections,
even when the principal matrix and the reference both vary. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


namespace Path
open VaryMass Method

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β} (m : Method s)
  (r : Mesh s N τ) (hn : 0 < n) {D : Set ℝ} (p : Path D)

theorem amplitude (n : ℝ) (j : ℕ) {b : ℝ → Sample (Space Ω)} (z : Space Ω)
    (he : ∀ x ∈ D, (b x).ref.D = (p.ref x).D)
    (hc : ContinuousOn (fun x => (b x).V z) D)
    (hg : ∀ x ∈ D, Screen.Lower (p.symbol x) (Screen.form ((b x).A z))
      (r.t (j+1)) (10*s.δ)) :
    ContinuousOn (fun x => m.amplitude W r (p.symbol x) n j (b x) z) D := by
  refine mask_cont (fun x => m.test r (p.symbol x) n j (b x)) m.d
    (Real.sqrt_pos.mpr (r.pos (j+1))) (m.input W r n j) z ?_
  intro u y hy
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) s.pos
  have ht := r.pos (j+1)
  let d := 10*s.δ
  refine p.from_cost (t := r.t (j+1)) (δ := d) z hc hy
    (7*(L/m.H+L/d)*(2*m.H+1+6*d)) ?_
  have hh : ∀ᶠ x in 𝓝[D] y, ‖(b x).V z‖ ≤ ‖(b y).V z‖+1 :=
    (hc.norm y hy).tendsto.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [hh,self_mem_nhdsWithin] with x hx hx'
  let ε := p.difference x y + ‖(b x).V z - (b y).V z‖
  have hv : ‖(b x).V z - (b y).V z‖ ≤ ε := le_add_of_nonneg_left (p.diff_nn _ _)
  have hε := (norm_nonneg _).trans hv
  have hm (i j) : |p.G x i j - p.G y i j| ≤ ε :=
    (p.diff_le x y i j).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hs : 0 ≤ 7*p.cost z b (r.t (j+1)) d x y :=
    mul_nonneg (by norm_num) (mul_nonneg hε (by unfold budget d; positivity))
  have h₁ := Frozen.compare hd s.small ht (p.cube x) (p.cube y) (he _ hx') (he _ hy)
    (hg _ hy) hε hm hv (le_add_of_nonneg_right zero_le_one)
  have h₂ := Frozen.compare hd s.small ht (p.cube y) (p.cube x) (he _ hy) (he _ hx')
    (hg _ hx') hε (fun i j => by rw [abs_sub_comm]; exact hm _ _) (by rwa [norm_sub_rev]) hx
  rw [m.test_on_gap r _ n j _ z (hg x hx'),m.test_on_gap r _ n j _ z (hg y hy)]
  exact (decision_change ht hd hs
    ((Frozen.above hd s.small _).lower ht (hg x hx'))
    ((Frozen.above hd s.small _).lower ht (hg y hy)) h₁ h₂
    (m.probes (Real.sqrt (r.t (j+1)))) m.pos hL.le hS (m.width.B*Real.sqrt (r.t (j+1)))
    (m.C*n*Real.sqrt (r.t (j+1))) u).trans_eq (by unfold d; ring)

theorem advance (f : ℝ → Rule (Space Ω)) (d : ℝ → Sample (Space Ω)) (j : ℕ) (z : Space Ω) :
    ∃ T : UnitTorusOperator, ∀ x, (VaryMass.phase r hn (f x) (d x) (j+1)).V z =
      (VaryMass.phase r hn (f x) (d x) j).V z + Screen.correction s.M (r.t (j+1)) T
        (Screen.multiplication ((f x).m j (VaryMass.phase r hn (f x) (d x) j) z)) := by
  refine ⟨(((f 0).flow r hn (d 0)).layer (d 0) j).Φ,?_⟩
  intro x
  unfold VaryMass.phase
  rw [← (f x).change r hn (d x) j z]
  rfl

theorem phases (d : ℝ → Sample (Space Ω)) (z : Space Ω)
    (he : ∀ x ∈ D, (d x).ref.D = (p.ref x).D)
    (hc : ContinuousOn (fun x => (d x).V z) D)
    (hg : ∀ x ∈ D, ∀ l < r.k, Screen.Lower (p.symbol x)
      (Screen.form ((VaryMass.phase r hn (m.rule W r (p.symbol x) n) (d x) l).A z))
      (r.t (l+1)) (10*s.δ))
    {j : ℕ} (hj : j ≤ r.k) :
    ContinuousOn (fun x => (VaryMass.phase r hn (m.rule W r (p.symbol x) n) (d x) j).V z) D := by
  let f (x : ℝ) := m.rule W r (p.symbol x) n
  induction j with
  | zero => exact hc
  | succ j ih =>
    let b (x) := VaryMass.phase r hn (f x) (d x) j
    have hu : ContinuousOn (fun x => (b x).V z) D := ih (Nat.le_of_succ_le hj)
    have hh (x) : (b x).ref = (d x).ref := (f x).principal r hn (d x) j
    have ha := p.amplitude W m r n j z (b := b) (fun x hx => by rw [hh]; exact he x hx)
      hu (fun x hx => hg x hx j hj)
    obtain ⟨T,ht⟩ := advance r hn f d j z
    have hk : ContinuousOn (fun x => Screen.multiplication ((f x).m j (b x) z)) D :=
      multiplication_cont.comp_continuousOn ha
    have hT : Continuous (fun K => Screen.correction s.M (r.t (j+1)) T K) := by
      unfold Screen.correction
      fun_prop
    exact (hu.add (hT.comp_continuousOn hk)).congr (fun x _ => ht x)

end Path

end Critical.Shield.VaryMatrix
