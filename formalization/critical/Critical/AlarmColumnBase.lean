import Critical.AlarmColumnFourth
import Critical.AlarmColumnNearSeed
import Critical.AlarmColumnInserted

/-! Initial fourth moment under the actual record law. The local
multiplication commutes with cell restrictions, giving a completion
cost with no microscopic loss. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n w δ κ C γ α D K E J : ℝ} {s : Setup β}
    {i : Cutoff} {m : Method s} {r : Mesh s N τ}
    {L B c H : ℝ} {hn : 0 < n} {j : ℕ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)



def startJet (δ κ : ℝ) := (16+2*greenCost δ κ 1)/4

theorem startJet_nonneg (hd : 0 < δ) (κ : ℝ) : 0 ≤ startJet δ κ := by
  have hh := greenCost_nonneg hd κ 1
  unfold startJet
  positivity

theorem start_delta {a : RealAxis.HeatSymbol} {d : Kinetic} {p q : Medium a d (w^2) δ}
    (h : StartSite p κ) (h' : StartSite q κ) (b : Cover w) (i : Fin b.n) :
    ‖slice b i ((p.U-q.U) (p.state unitVector))‖ ≤ startJet δ κ := by
  rw [ContinuousLinearMap.sub_apply,slice_sub]
  exact ((norm_sub_le _ _).trans (add_le_add (h.acted b i h)
    (h'.acted b i h))).trans_eq (by unfold startJet; ring)

def fourthPrice (C γ δ κ A D : ℝ) :=
  (sampleCost C γ * greenCost δ κ 1)^4*noiseConstant A D

theorem fourthPrice_nonneg (C γ δ κ A D : ℝ) : 0 ≤ fourthPrice C γ δ κ A D := by
  unfold fourthPrice noiseConstant
  positivity

theorem raw_fourth (p : Tape 0 → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (b : Cover w)
    (h : ∀ u, (p u).U = (base i B c (matrixKinetic G hG) 0).V u)
    (hp : ∀ u, StartSite (p u) κ)
    (hB : 0 ≤ B)
    (hD : ∀ y, ‖initialNoiseTest φ i.positive y‖ ≤ D/i.ε^2)
    (hw : 0 < w) (hh : Traces w C γ hw hG)
    {x : ℝ} (he : Real.exp x = w)
    {V : Space Ω → UnitTorusOperator} (hv : ∀ z, V z = (p (m.data W φ i r 0 z)).effective)
    {A : ℝ} (hc : i.length^2*(((4*w)^4)^2 * noisePrice i (c-1) D) ≤ noiseConstant A D)
    (y : UnitTorus) :
    (∫ z, charge V x (Real.sqrt i.length*w^2) y z ^ 4 ∂(supply P)) ≤
      fourthPrice C γ δ κ A D := by
  let Z := m.data W φ i r 0
  let Y l z := ‖slice b l ((p (Z z)).U unitVector)‖^4
  let M := ((4*w)^4)^2 * noisePrice i (c-1) D
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (noisePrice_nonneg i _ _)
  have hz : Measurable Z := m.data_measurable W φ i r 0
  have hm : Measurable (fun u => (p u).U unitVector) := by
    simp_rw [h]
    exact (base i B c (matrixKinetic G hG) 0).meas _
  have hi (l) : Integrable (Y l) (supply P) := by
    have hu := (((slice_continuous b l).measurable.comp hm).comp hz).norm
    refine memLp_one_iff_integrable.mp (MemLp.of_bound
      (hu.pow_const 4).aestronglyMeasurable (2^4) ?_)
    filter_upwards with z
    unfold Y
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hp _).amplitude b l) 4
  have h₄ (l) : (∫ z, Y l z ∂(supply P)) ≤ M := by
    have hl := hi l
    unfold Y at hl ⊢
    simp_rw [h] at hl ⊢
    exact cell_fourth W φ i m r (c-1) b l hw hB hD hl
  have hf := sample_fourth hw (hp 0).gap (hp 0).slope b (fun z => p (Z z))
    (fun z => (hp _).transfer) (hh y) hM hi h₄
  simp_rw [charge,hv,raw_at hw he,mul_pow]
  rw [integral_const_mul,show Real.sqrt i.length^4 = i.length^2 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt i.length_pos.le]]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  unfold fourthPrice
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (by positivity))
  unfold M
  field_simp
  ring

end Critical.Shield.Alarm.Mass
