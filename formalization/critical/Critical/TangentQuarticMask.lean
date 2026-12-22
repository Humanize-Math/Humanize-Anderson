import Critical.TangentQuarticUnion
import Critical.SpatialScarcity
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticMaskProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath

theorem mask_flag (ha : AdmissibleRecord W₀ φ q m L B J a) (hj : j ≤ a.r.k)
    (hp : priorSafe a P j) (i : ℕ) (hi : i < j) (u : Fin (a.r.tiles i).n) :
    (supply P).real (a.site i u).relaxed ≤ Real.exp (-(β/2)*a.i.length) := by
  refine (hp i hi u).trans ?_
  change Seed.deviation (a.site i u).i (a.site i u).x (a.site i u).τ
    ((a.site i u).r.t ((a.site i u).j + 1)) ≤ _
  rw [← (a.site i u).price]
  have hl : β/3 ≤ (a.site i u).margin :=
    (ha.origin.regular.margin _ (hi.trans_le hj)).1
  have ht : -(Alarm.rate (a.site i u).margin) ≤ -(β/2) := by
    unfold Alarm.rate
    linarith only [hl,q.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht a.i.length_pos.le)

theorem quiet_flag (hM : 1 ≤ M) (hσ : 0 < σ) (hκ : 0 < κ)
    (hr : Real.exp (-(κ/3)*M) ≤ 1/M)
    (hs : a.τ ≤ quarterTime t i) (h : ¬ flagged a W₀ j t M z x i) :
    Quiet a W₀ (ticks a) j (stepRadius t i) κ (M^(-1/2+σ)) z x := by
  have hm : 0 < M := by linarith
  have hu : 1/M ≤ M^(-1/2+σ) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  intro l hl ha hb y hy
  have hh : stepRadius t i ^2 /M^(-1/2+σ) ≤ M*stepRadius t i^2 := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hu).trans_eq ?_
    rw [one_div,div_inv_eq_mul,mul_comm]
  have hd : M ≤ dist x y / stepRadius t i := by
    rw [le_div_iff₀ (step_pos t i)]
    exact le_of_not_gt fun hu' => h ⟨hs,l,hl,ha,hb.trans hh,y,hu'.le,hy⟩
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd
    (by linarith : -(κ/3) ≤ 0))) (hr.trans hu)

theorem mask_cell (ha : AdmissibleRecord W₀ φ q m L B J a) (hj : j ≤ a.r.k)
    (hp : priorSafe a P j) (hK : 0 < K) (hD : 0 < C) (h : Sites W₀ φ a C)
    (t : ℝ) (i : ℕ) (x : UnitTorus) :
    ∃ E, Reads W₀ φ a x ((C+K+3)*Real.sqrt K*stepRadius t i) E ∧
      (supply P).real E ≤ a.r.k*(2*(K+3)+1)^4*Real.exp (-(β/2)*a.i.length) ∧
      ∀ z ∉ E, ∀ y, dist y x ≤ stepRadius t i → ¬ flagged a W₀ j t K z y i := by
  classical
  let V := choices a j x (stepRadius t i) K
  choose! f hf hr hw using fun (v : Address a) (hv : v ∈ V) =>
    h v.1 (((mem_choices v).mp hv).1.trans_le hj) v.2
  refine ⟨⋃ v ∈ V, f v,reads_union f V ?_,?_,?_⟩
  · intro v hv
    exact choices_read hK hD (step_pos t i) hv (hw _ hv)
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => Real.exp (-(β/2)*a.i.length)) ?_).trans ?_)
    · intro v hv
      exact (measureReal_mono (hr v hv)).trans (mask_flag ha hj hp _ ((mem_choices v).mp hv).1 _)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (choices_size hj hK x _) (Real.exp_pos _).le
  intro z hz y hy he
  obtain ⟨v,hv,he⟩ := choices_hit hK hy he
  exact hz (mem_iUnion₂.mpr ⟨v,hv,hf _ hv he⟩)


end Critical.Shield.Spatial.Quartic
