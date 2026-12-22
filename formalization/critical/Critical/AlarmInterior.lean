import Critical.AlarmBreakdown

/-! A larger box works with the exact dependence radius. At relative
cut L⁻²⁰ we use a side of order L⁴ and a strip of order L. The fraction
of strip cells is at most a constant times L⁻³. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter
open scoped Topology
set_option maxHeartbeats 550000

structure WideBox (L r ρ D C : ℝ) where
  n : ℕ
  m : ℕ
  s : ℕ
  boxes : 0 < n
  side : 0 < m
  inside : 2*s ≤ m
  low : ρ/2 ≤ 1/((n*m:ℕ):ℝ)
  high : 1/((n*m:ℕ):ℝ) ≤ ρ
  narrow : 1/(n:ℝ) ≤ r
  reach : D ≤ (s:ℝ)/((n*m:ℕ):ℝ)
  width : D ≤ 1/(n:ℝ)
  amplitude : (m:ℝ) ≤ 2*L^4
  fraction : (s:ℝ)/(m:ℝ) ≤ (2*C+1)*L^(-3:ℝ)

theorem wide_boxes {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {r ρ D : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      0 ≤ D → D ≤ C*L*ρ → Nonempty (WideBox L r ρ D C) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*C+2)]
    with L h₂ hcL r ρ D hr hr' hρ hd hu
  have hL : 1 ≤ L := by linarith only [h₂]
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < ρ := by rw [hρ]; positivity
  let m := ⌈L^4⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hlo : L^4 ≤ (m:ℝ) := Nat.le_ceil _
  have hhi : (m:ℝ) ≤ 2*L^4 := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity)).le
    linarith only [h,one_le_pow₀ (n := 4) hL]
  have hfit : (m:ℝ)*ρ ≤ r := by
    rw [hρ,← mul_assoc]
    refine mul_le_of_le_one_left hr.le ?_
    have h : (m:ℝ) ≤ L^(20:ℝ) := calc
      _ ≤ 2*L^4 := hhi
      _ ≤ L*L^4 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = L^(5:ℝ) := by
        rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]; ring
      _ ≤ L^(20:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    rw [Real.rpow_neg hl.le,← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < L^(20:ℝ))).mpr h
  have hD : 2*(D/ρ)+1 ≤ (2*C+1)*L := by
    linarith only [(div_le_iff₀ hp).mpr hu,hL]
  have hstrip : 2*(2*(D/ρ)+1) ≤ (m:ℝ) := calc
    _ ≤ 2*((2*C+1)*L) := mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = (4*C+2)*L := by ring
    _ ≤ L*L := mul_le_mul_of_nonneg_right hcL hl.le
    _ ≤ L^4 := by rw [← sq]; exact pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := hlo
  obtain ⟨n,s,hn,h₁,h₂',h₃,h₄,h₅,h₆⟩ :=
    exists_periodic_coarse_box_sizes hm hp (hfit.trans hr') hd hstrip
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnw : 1/(n:ℝ) ≤ r := by
    have he : 1/(n:ℝ) = (m:ℝ)*(1/((n*m:ℕ):ℝ)) := by push_cast; field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left h₂' hm'.le).trans hfit
  refine ⟨⟨n,m,s,hn,hm,h₅,h₁,h₂',hnw,h₃,h₆,hhi,?_⟩⟩
  refine (div_le_div_of_nonneg_right (h₄.trans hD) hm'.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (2*C+1)*L)
    (by positivity : 0 < L^4) hlo).trans_eq ?_
  rw [Real.rpow_neg hl.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  ring

end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

private theorem flat_amplitude {L r ρ C A : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hr : 0 < r) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : ρ = L^(-20:ℝ)*r)
    (hm : (m:ℝ) ≤ 2*L^4) :
    2*((3:ℝ)^6*(A/r^2)*(m:ℝ)^4*(C*ρ^2*L^4)) ≤
      (2*3^6*A*2^4*C)*L^(-20:ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have hh : (L^(-20:ℝ))^2*L^20 = L^(-20:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast L 20,← Real.rpow_add hp]
    congr 1
    norm_num
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 4)
      (by positivity : 0 ≤ (3:ℝ)^6*(A/r^2))) (by positivity : 0 ≤ C*ρ^2*L^4))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_eq
  rw [← hh,he]
  field_simp [hr.ne']
  ring

private theorem flat_error {L r ρ C A T w : ℝ} (hL : 0 < L)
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

private theorem flat_strip {L C H A G T x : ℝ}
    (hL : 1 ≤ L) (hh : 0 ≤ H) (hg : 0 ≤ G)
    (hu : x ≤ (2*C+1)*L^(-3:ℝ)) (hx : 0 ≤ x)
    {w : ℝ} (hw : w ≤ H) :
    2*(G*A^2*x*w) + 2*(T*L^(-20:ℝ))^2 ≤
      (2*(G*A^2*(2*C+1)*H)+2*T^2)*L^(-3:ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have h : (L^(-20:ℝ))^2 ≤ L^(-3:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ G*A^2*x)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ G*A^2)) hh)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem breakdown_uniform {C A H : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      (_φ : UnitTorusMollifier) {r ρ D : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      0 ≤ D → D ≤ C*L*ρ → ∀ ψ : C(UnitTorus × UnitTorus,ℝ),
      (∀ x y, ‖ψ (x,y)‖ ≤ (A/r^2)*coarsePolynomialWeight r x) → ‖ψ‖ ≤ A/r^2 →
      k.weight ρ ≤ H →
      Patches μ V ht ψ ρ D (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)) →
      Breakdown μ (centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ))
        (K*L^(-20:ℝ)) (K*L^(-20:ℝ)) (K*L^(-3:ℝ)) := by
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
  filter_upwards [eventually_ge_atTop (1:ℝ),wide_boxes hc] with L hL h
  intro Z _ μ _ V t ht k φ r ρ D hr hr' hρ hD hs ψ hψ hψ' hω x
  have hp := zero_lt_one.trans_le hL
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
    (flat_amplitude hL hr hc ha hρ d.amplitude) (flat_error hp hr hc hρ hw') hstrip
  refine ⟨b,hb.trans ?_,hb'.trans (mul_le_mul_of_nonneg_right hYK (by positivity)),
    hs'.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hUK (by positivity)
  · refine (flat_strip (A := A) (T := Y) hL hh hG d.fraction
      (by positivity) hω).trans ?_
    exact mul_le_mul_of_nonneg_right hJK (by positivity)

end Critical.Shield.Alarm


