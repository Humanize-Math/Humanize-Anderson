import Critical.AlarmCrude
import PAM4D.UVBinaryCumulant
import Mathlib.Probability.Integration

/-! A two-slot covariance decays in the full four-endpoint diameter.
Use real-valued regional readings, zero for a long pair, to approximate
the two actual complex slots. No uniform bound on the unscaled kernel
and no stationarity of individual readings are needed. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {t r B K γ : ℝ} {ht : 0 < t}

def Proxies (μ : Measure Z) (V : Z → UnitTorusOperator) {t : ℝ} (ht : 0 < t)
    (r B K γ : ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ Y : UnitTorus → UnitTorus → Z → ℝ,
    (∀ x y, Measurable (Y x y)) ∧ (∀ x y, ∀ᵐ z ∂μ, |Y x y z| ≤ B) ∧
    (∀ x y, eLpNorm (slot ht r V x y - fun z => (Y x y z:ℂ)) 2 μ ≤
      ENNReal.ofReal (B*Real.exp (-(γ*R)))) ∧
    (∀ x y, R*r ≤ dist x y → Y x y = 0) ∧
    ∀ x y u v, K*(R*r) ≤ dist x u → IndepFun (Y x y) (Y u v) μ

private theorem four_points {q K : ℝ} (z : Fin 3 → UnitTorus)
    (hd : uvVertexDiameter (Fin.cons 0 z) = (K+2)*q) :
    let y := Fin.cons 0 z ∘ coarseCovarianceOrder
    q ≤ dist (y (0,false)) (y (0,true)) ∨ q ≤ dist (y (1,false)) (y (1,true)) ∨
      K*q ≤ dist (y (0,false)) (y (1,false)) := by
  intro y
  by_contra! h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hq := dist_nonneg.trans_lt h₀
  have hk := dist_nonneg.trans_lt h₂
  have he (i : Fin 2 × Bool) : dist (y i) (y (i.1,false)) < q := by
    rcases i with ⟨i,u⟩
    rw [dist_comm]
    fin_cases i <;> cases u <;> first | exact h₀ | exact h₁ | simpa only [dist_self] using hq
  have hc (i j : Fin 2) : dist (y (i,false)) (y (j,false)) < K*q := by
    fin_cases i <;> fin_cases j <;> first | exact h₂ | rw [dist_comm]; exact h₂ | simpa only [dist_self] using hk
  have hx (i j : Fin 2 × Bool) : dist (y i) (y j) < (K+2)*q := by
    have hh := he j
    rw [dist_comm] at hh
    linarith only [he i,hc i.1 j.1,hh,dist_triangle (y i) (y (i.1,false)) (y j),
      dist_triangle (y (i.1,false)) (y (j.1,false)) (y j)]
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun p : Fin 4 × Fin 4 ↦
      dist (Fin.cons (α := fun _ ↦ UnitTorus) 0 z p.1) (Fin.cons (α := fun _ ↦ UnitTorus) 0 z p.2))
  have hs := hx (coarseCovarianceOrder.symm p.1) (coarseCovarianceOrder.symm p.2)
  rw [← hd] at hs
  simp only [y,Function.comp_apply,Equiv.apply_symm_apply,uvVertexDiameter,hp] at hs
  exact lt_irrefl _ hs

omit [IsProbabilityMeasure μ] in
private theorem cancel (Y : Fin 2 → Z → ℝ) (hm : ∀ i, Measurable (Y i))
    (h : Y 0 = 0 ∨ Y 1 = 0 ∨ IndepFun (Y 0) (Y 1) μ) :
    uvOrderedCumulant μ (fun i z => (Y i z : ℂ)) = 0 := by
  rw [uvOrderedCumulant_two]
  rcases h with h|h|h
  · simp [h]
  · simp [h]
  · have he := h.integral_mul' (hm _).aestronglyMeasurable (hm _).aestronglyMeasurable
    simp only [← Complex.ofReal_mul,integral_complex_ofReal]
    rw [he,sub_self]

theorem Proxies.mixing (p : Proxies μ V ht r B K γ) (k : Kernel μ V ht)
    (hr : 0 < r) (hB : 0 ≤ B) (hK : 0 ≤ K) (hγ : 0 < γ) :
    Mixing μ V ht r ((Fintype.card (Fin 2 → Bool):ℝ)*cumulantWeightSum (Fin 2)*B^2) (γ/(K+2)) := by
  intro z y
  let d := uvVertexDiameter (Fin.cons (α := fun _ => UnitTorus) 0 z)
  let R := d/r/(K+2)
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨Y,hm,hb,he,hf,hi⟩ := p R hR
  let X (i : Fin 2) := slot ht r V (y (i,false)) (y (i,true))
  let T (i : Fin 2) := Y (y (i,false)) (y (i,true))
  let U (i : Fin 2) (z : Z) := (T i z : ℂ)
  have hX (i) : Measurable (X i) := slot_measurable k r _ _
  have hU (i) : Measurable (U i) := Complex.continuous_ofReal.measurable.comp (hm _ _)
  have hu : uvOrderedCumulant μ U = 0 := by
    apply cancel T (fun _ => hm _ _)
    have hq : d = (K+2)*(R*r) := by
      unfold R
      field_simp
      ring
    rcases four_points z hq with h|h|h
    · exact Or.inl (hf _ _ h)
    · exact Or.inr (Or.inl (hf _ _ h))
    · exact Or.inr (Or.inr (hi _ _ _ _ h))
  have hu' (i : Fin 2) : eLpNorm (U i) 2 μ ≤ ENNReal.ofReal B := by
    have hh : ∀ᵐ z ∂μ, ‖U i z‖ ≤ B := by
      simpa only [U,T,Complex.norm_real,Real.norm_eq_abs] using hb (y (i,false)) (y (i,true))
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using eLpNorm_le_of_ae_bound (p := 2) hh
  have hu'' (i : Fin 2) : eLpNorm (X i - U i) 2 μ ≤
      ENNReal.ofReal (B*Real.exp (-(γ*R))) := he _ _
  have ha := norm_uvOrderedCumulant_sub_le_of_slotLpError X U hX hU
    (by positivity : 0 ≤ B*Real.exp (-(γ*R)))
    (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))
    (by simpa using hu') (by simpa using hu'')
  rw [hu,sub_zero,Fintype.card_fin,show 2-1=(1:ℕ) by decide,pow_one] at ha
  refine ha.trans_eq ?_
  rw [show γ*R = γ/(K+2)*(d/r) by unfold R; ring]
  unfold d
  ring!

end Critical.Shield.Alarm

