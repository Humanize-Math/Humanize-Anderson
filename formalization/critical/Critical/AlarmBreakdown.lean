import Critical.AlarmTile
import Critical.AlarmWide
import Critical.AlarmStrip
import Critical.AlarmDiagonal

/-! Block bounds at the mesoscopic cut. A linear dependence radius costs
four powers of L for the second end and twelve for the box volume. After
the L⁻⁴⁰ factor from the two heat scales the box bound is O(L⁻²⁴). -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

private theorem tile_amplitude {L r ρ C A : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hr : 0 < r) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : ρ = L^(-20:ℝ)*r)
    (hm : (m:ℝ) ≤ 2*L^3) :
    2*((3:ℝ)^6*(A/r^2)*(m:ℝ)^4*(C*ρ^2*L^4)) ≤
      (2*3^6*A*2^4*C)*L^(-20:ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have hh : (L^(-20:ℝ))^2*L^16 = L^(-24:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast L 16,← Real.rpow_add hp]
    congr 1
    norm_num
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 4)
      (by positivity : 0 ≤ (3:ℝ)^6*(A/r^2))) (by positivity : 0 ≤ C*ρ^2*L^4))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans (b := (2*3^6*A*2^4*C)*L^(-24:ℝ)) ?_
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      (by positivity))
  apply le_of_eq
  rw [← hh,he]
  field_simp [hr.ne']
  ring

private theorem tile_error {L r ρ C A T w : ℝ} (hL : 0 < L)
    (hr : 0 < r) (hc : 0 ≤ C) (he : ρ = L^(-20:ℝ)*r)
    (hw : w ≤ T*A*(r/ρ)^2/ρ^2) :
    2*(w*(C*ρ^2*L^(-60:ℝ))) ≤ (2*T*A*C)*L^(-20:ℝ) := by
  have he' : (L^(-20:ℝ))⁻¹^2*L^(-60:ℝ) = L^(-20:ℝ) := by
    rw [← Real.rpow_neg hL.le,← Real.rpow_mul_natCast hL.le,← Real.rpow_add hL]
    congr 1
    norm_num
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ C*ρ^2*L^(-60:ℝ)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [he]
  have hq : 0 < L^(-20:ℝ) := by positivity
  calc
    _ = (2*T*A*C)*((L^(-20:ℝ))⁻¹^2*L^(-60:ℝ)) := by field_simp; ring
    _ = _ := by rw [he']

private theorem tile_strip {L C H A G T x : ℝ} (p : ℕ)
    (hL : 1 ≤ L) (hh : 0 ≤ H) (hg : 0 ≤ G)
    (hu : x ≤ (2*C+1)*L^(-2:ℝ)) (hx : 0 ≤ x)
    {w : ℝ} (hw : w ≤ H*(1+Real.log L)^p*L^(-1:ℝ)) :
    2*(G*A^2*x*w) + 2*(T*L^(-20:ℝ))^2 ≤
      (2*(G*A^2*(2*C+1)*H)+2*T^2)*(1+Real.log L)^p*L^(-3:ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have hl := Real.log_nonneg hL
  have he : L^(-2:ℝ)*L^(-1:ℝ) = L^(-3:ℝ) := by
    rw [← Real.rpow_add hp]; congr 1; norm_num
  have h : (L^(-20:ℝ))^2 ≤ L^(-3:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  rw [add_mul,add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ G*A^2*x)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ G*A^2))
      (by positivity : 0 ≤ H*(1+Real.log L)^p*L^(-1:ℝ))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [← he]; ring
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith only [hl]))) h (by positivity) (by positivity)

theorem breakdown {C A H : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      (_φ : UnitTorusMollifier) {r ρ D : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      0 ≤ D → D ≤ C*L*ρ → ∀ ψ : C(UnitTorus × UnitTorus,ℝ),
      (∀ x y, ‖ψ (x,y)‖ ≤ (A/r^2)*coarsePolynomialWeight r x) → ‖ψ‖ ≤ A/r^2 →
      k.weight ρ ≤ H*(1+Real.log L)^p*L^(-1:ℝ) →
      Patches μ V ht ψ ρ D (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)) →
      Breakdown μ (centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ))
        (K*(1+Real.log L)^p*L^(-20:ℝ)) (K*L^(-20:ℝ)) (K*(1+Real.log L)^p*L^(-3:ℝ)) := by
  obtain ⟨G,hG,hg⟩ := Kernel.mesh
  obtain ⟨T,hT,hw⟩ := exists_sum_physicalCoarseMeshPairWeight_le
  let U := 2*3^6*A*2^4*C
  let Y := 2*T*A*C
  let J := 2*(G*A^2*(2*C+1)*H)+2*Y^2
  let K := max (max U Y) J
  have hU : 0 ≤ U := by unfold U; positivity
  have hUK : U ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hYK : Y ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hJK : J ≤ K := le_max_right _ _
  refine ⟨K,hU.trans hUK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),tilings hc] with L hL h
  intro Z _ μ _ V t ht k φ r ρ D hr hr' hρ hD hs ψ hψ hψ' hω x
  have hp := zero_lt_one.trans_le hL
  have hl := Real.log_nonneg hL
  have hρ' : 0 < ρ := by rw [hρ]; positivity
  have hρr : ρ ≤ r := by
    rw [hρ]
    exact mul_le_of_le_one_left hr.le
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  obtain ⟨d⟩ := h hr hr' hρ hD hs
  have hw' := hw (Nat.mul_pos d.boxes d.side) hr hρ' hρr ha d.low d.high
  have hv := hg k d.boxes d.side d.inside hr hρ' (sq_nonneg A)
    d.narrow (d.high.trans hρr) ψ (by
      intro y z
      refine (mul_le_mul (hψ y (y+z 0))
        ((ψ.norm_coe_le_norm _).trans hψ') (norm_nonneg _)
        (mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg _))).trans_eq ?_
      field_simp
      ring)
  let v := G*A^2*((d.s:ℝ)/(d.m:ℝ))*k.weight ρ
  have hstrip : strip_control μ V ht ψ d.n d.m d.s v := hv
  obtain ⟨b,hb,hb',hs'⟩ := x.extract φ d.boxes d.side d.high hr hρr ha hψ hD d.reach d.width
    (tile_amplitude hL hr hc ha hρ d.amplitude) (tile_error hp hr hc hρ hw') hstrip
  refine ⟨b,hb.trans ?_,hb'.trans (mul_le_mul_of_nonneg_right hYK (by positivity)),
    hs'.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (hUK.trans (le_mul_of_one_le_right (hU.trans hUK)
        (one_le_pow₀ (by linarith only [hl])))) (by positivity)
  · refine (tile_strip (A := A) (T := Y) p hL hh hG d.fraction
      (by positivity) hω).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJK
      (by positivity)) (by positivity)

end Critical.Shield.Alarm
