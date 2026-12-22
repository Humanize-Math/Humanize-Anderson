import Critical.SpatialRestartModerateDiagonal
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance moderateClipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 660000


namespace Point

variable {L C H M A D r s t t' ρ : ℝ} {Z : Type} [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {V : Z → UnitTorusOperator}

private theorem first_decay (hL : 1 ≤ L) (ha : A ≤ L)
    {p : ℝ} (hp : p ≤ -3) : A*L^p ≤ 1/L^2 := by
  have hh := zero_lt_one.trans_le hL
  refine (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hL hp)
    (Real.rpow_nonneg hh.le _) hh.le).trans_eq ?_
  rw [Real.rpow_neg hh.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  ring

private theorem moderate_variance {ht : 0 < t} (k : Kernel μ V ht)
    (hL : 1 ≤ L) (hr : 0 < r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : A*H ≤ L) (hw : k.weight (L^(-20:ℝ)*r) ≤ H)
    (hm : ProbabilityTheory.variance (Kernel.constant V) μ ≤ M/L)
    {R : ℝ} (hR : 0 < R) (hl : R ≤ L)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (hd : Kernel.datum ψ ≤ D/R)
    (hx : ∀ z : Fin 3 → UnitTorus,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        (A/r)*uvVertexDiameter (Fin.cons 0 z)) :
    ProbabilityTheory.variance
      (centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ)) μ ≤
        (1+D*M)/(L*R) := by
  have hp := zero_lt_one.trans_le hL
  have he := k.replace (mul_pos (Real.rpow_pos_of_pos hp (-20:ℝ)) hr)
    (div_nonneg hA hr.le) ψ hx
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  have he' : A/r*(L^(-20:ℝ)*r)*k.weight (L^(-20:ℝ)*r) ≤ 1/L^2 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    have h := first_decay hL ha (show (-20:ℝ) ≤ -3 by norm_num)
    exact le_trans (le_of_eq (by field_simp; ring)) h
  have hh := (abs_le.mp (he.trans he')).2
  have hu := mul_le_mul hd hm (variance_nonneg _ _) (div_nonneg hD hR.le)
  have he'' : 1/L^2 ≤ 1/(L*R) := by rw [sq];gcongr
  refine (sub_le_iff_le_add.mp hh).trans ((add_le_add he'' hu).trans_eq ?_)
  field_simp
  ring

theorem moderate_clipped (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      (_φ : UnitTorusMollifier) {r ρ : ℝ} (hr : 0 < r), r ≤ 1 → ρ = L^(-20:ℝ)*r →
      k.weight ρ ≤ H → ProbabilityTheory.variance (Kernel.constant V) μ ≤ M/L →
      (∀ ψ, ∃ d : ℝ, 0 ≤ d ∧ d ≤ C*L*ρ ∧
        Nonempty (Patches μ V ht ψ ρ d (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)))) →
      ∀ {s : ℝ} (hs : 0 < s), s ∈ Icc (1/32) (1/16) → ∀ y : UnitTorus, ∀ {z : ℝ},
      0 < z → z ≤ 1 → ∀ {R : ℝ}, 1 ≤ R → R ≤ L → R ≤ Real.exp (‖y‖/r) →
      μ.real {ω | z/8 ≤ |clipped μ V ht hr hs y ω|} ≤ 2*Real.exp (-(c*(L*R)*z^2)) := by
  have hlo : (0:ℝ) < 1/32 := by norm_num
  have hhi : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨A,_,hA,_,hψ⟩ := exists_physicalClippedPointHeatTensor_covariance_test hlo hhi
  obtain ⟨D,hD,hdiag⟩ := weighted_diagonal
  obtain ⟨K,_,h⟩ := breakdown_uniform hC hA hH
  obtain ⟨c,hc,hc'⟩ := Blocks.moderate (show 0 ≤ 1+D*M by positivity) (9^4-1)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (A*H),
    eventually_ge_atTop K] with L hb hL ha hk
  intro Z _ μ _ V t ht k φ r ρ hr hu hρ hw hm hP s hs he y z hz hz' R hR hrL hrD
  subst ρ
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have hper : 2*Real.sqrt (4*(1/16:ℝ)) ≤ 1/r := by
    have hh : Real.sqrt (4*(1/16:ℝ)) ≤ 1/2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (show 2*Real.sqrt (4*(1/16:ℝ)) ≤ 1 by linarith).trans
      ((le_div_iff₀ hr).mpr (by simpa only [one_mul] using hu))
  obtain ⟨hp,hq,hx,_⟩ := hψ hr hper he he y
  let ψ := physicalClippedPointHeatTensor hr hs hs y
  obtain ⟨d,h₀,h₁,⟨p⟩⟩ := hP ψ
  obtain ⟨b,hb,hb',hs'⟩ := hb k φ hr hu rfl h₀ h₁ ψ hp hq hw p
  have hd : Kernel.datum ψ ≤ D/R := by
    refine (hdiag hr hu he y hr hs).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hD (zero_lt_one.trans_le hR) hrD
  have hv := moderate_variance k hL hr hA hD ha hw hm (zero_lt_one.trans_le hR) hrL ψ hd hx
  have h2 : 1/L^2 ≤ 1/(L*R) := by rw [sq];gcongr
  have h20 := (first_decay hL hk (by norm_num : (-20:ℝ) ≤ -3)).trans h2
  exact hc' b (one_le_mul_of_one_le_of_one_le hL hR) hv (hb.trans h20) (hb'.trans h20)
    (hs'.trans ((first_decay hL hk (by norm_num : (-3:ℝ) ≤ -3)).trans h2)) hz hz'

end Point
end Critical.Shield.Alarm
