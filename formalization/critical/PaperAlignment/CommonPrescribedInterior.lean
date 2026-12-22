import PaperAlignment.CommonPrescribedOpen

/-! The mass localization at a fixed reference implies a strict
interior condition even at the upper end of a frozen strip. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
open Method

private theorem clips_strict (s : Gauge W φ m B n) {x : State}
    (hm : 0 < L) (hu : L ≤ (⌊n⌋₊:ℝ)+1) (hx : |x.1| < 2*Real.exp (2*L)) :
    s.startTime*(|x.1-1|+B*Real.exp (2*L)) < 1/8 := by
  have hb := (s.start 0).hb
  have hc : |x.1-1| < (2+1)*Real.exp (2*L) := by
    have h := abs_sub x.1 1
    rw [abs_one] at h
    linarith only [hx,h,Real.add_one_le_exp (2*L),hm]
  refine (mul_lt_mul_of_pos_left (add_lt_add_right hc (B*Real.exp (2*L))) s.startTime_pos).trans_le ?_
  rw [← add_mul,Gauge.startTime,micro,record_length]
  have h₀ : Real.exp (-2*((⌊n⌋₊:ℝ)+1)) * Real.exp (2*L) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hu]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]

theorem anchor_interior {i : Cutoff} {C : ℝ} (hC : 0 ≤ C)
    (a : Gauge W φ m B n) (hn : n ≤ i.length) (hu : i.length ≤ (⌊n⌋₊:ℝ)+1)
    (hN : C * (2*Real.pi)^2 ≤ n) (hG : matrixCube Gₐ (1/128))
    (hnear : ∀ l k, |G x l k - Gₐ l k| ≤ (n^4)⁻¹)
    (hx : |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4)
    (hg : x.2.1 = coupling i.strength i.ε)
    (hm : |x.1 - 1| < C * x.2.1^2 * (i.ε⁻¹)^2/2) :
    Interior a i.length x := by
  have hi := i.length_pos
  have hh : x.2.1 * Real.sqrt i.length = i.strength := by
    rw [hg]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hi).ne'
  have hg' : 0 < x.2.1 := by rw [hg];exact div_pos i.coupling_pos (Real.sqrt_pos.mpr hi)
  have he := strength_open hG hx
  have hd : C * x.2.1^2 ≤ 1 := by
    have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le he.2.le 2)
      hC).trans (hN.trans hn)
    apply le_of_mul_le_mul_right _ hi
    rw [one_mul]
    rw [← hh,mul_pow,Real.sq_sqrt hi.le,← mul_assoc] at hc
    exact hc
  have hmass : |x.1| < 2*Real.exp (2*i.length) := by
    rw [inv_pow,← one_div,Seed.inv_sq] at hm
    have hh := abs_sub_abs_le_abs_sub x.1 1
    rw [abs_one] at hh
    have hd' := mul_le_mul_of_nonneg_right hd (Real.exp_pos (2*i.length)).le
    linarith only [hh,hm,hd',Real.add_one_le_exp (2*i.length),hi]
  exact ⟨hi,hg',hh.symm ▸ he,hmass,near_matrix (by linarith only [a.large]) hG hnear,
    clips_strict a hi hu hmass⟩

#print axioms anchor_interior
end Critical.Shield.Prescribed
