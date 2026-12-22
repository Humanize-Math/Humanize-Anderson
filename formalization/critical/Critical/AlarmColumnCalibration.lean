import Critical.AlarmColumnCrossing

/-! A single choice of radius and exponent works simultaneously at
all the inserted scales. The exponential cutoff cost from comparing
arbitrary completions is absorbed at distance proportional to N. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace Topology
local instance colCalibrationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 880000

variable {β F κ n τ δ K M J D Q : ℝ} (s : Setup β)


private theorem exp_dose (hd : 0 < δ) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (ht : Real.exp (-6*n) ≤ τ) :
    possibleDose δ (K/τ) ≤ possibleDose δ K * Real.exp (12*n) := by
  let e := Real.exp (6*n)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have he' : Real.exp (-6*n) = e⁻¹ := by rw [neg_mul,Real.exp_neg]
  have hp := (Real.exp_pos _).trans_le ht
  have hh : K/τ ≤ K*e := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [he'] at ht
    exact (inv_anti₀ (by unfold e; positivity) ht).trans_eq (inv_inv e)
  have h₁ := add_le_add hh hh
  have h₂ : 1+K/τ/δ ≤ e + K*e/δ := add_le_add he (div_le_div_of_nonneg_right hh hd.le)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by unfold e; positivity)
  rw [show Real.exp (12*n) = e*e by unfold e; rw [← Real.exp_add]; congr 1; ring]
  exact h₃.trans_eq (by unfold possibleDose; ring)

theorem sample_envelope {C γ α R : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (hK : 0 ≤ K) (hn : 0 ≤ n) (ht : Real.exp (-6*n) ≤ τ)
    (hF : 0 < F) (hr : 192 ≤ sampleRate γ κ*F)
    (ha : 16*α ≤ sampleRate γ κ)
    (hR : F*n/4 ≤ R) :
    sampleError C γ δ κ (possibleDose δ (K/τ)) * Real.exp (-(sampleRate γ κ)*(R/2)) ≤
      sampleError C γ δ κ (possibleDose δ K) * Real.exp (-(4*α*R)) := by
  let A := sampleError C γ δ κ (possibleDose δ K)
  have he : sampleError C γ δ κ (possibleDose δ (K/τ)) ≤ A * Real.exp (12*n) := by
    have hu := mul_le_mul_of_nonneg_left (exp_dose hd hK hn ht) (remote_nonneg hd κ 1)
    have hv := le_mul_of_one_le_right (mul_nonneg zero_le_two (stateCost_nonneg hd κ))
      (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 12*n))
    exact (mul_le_mul_of_nonneg_left (add_le_add hv hu)
      (sampleCost_nonneg hc γ)).trans_eq (by unfold A sampleError; ring)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (sampleError_pos hc hd (possibleDose_pos hd hK) γ κ)
  have hL : 0 < sampleRate γ κ := pos_of_mul_pos_left (by linarith only [hr] :
    0 < sampleRate γ κ*F) hF.le
  have hR' : 0 ≤ R := le_trans (by positivity) hR
  linarith only [mul_le_mul_of_nonneg_right hr hn,mul_le_mul_of_nonneg_left hR hL.le,
    mul_le_mul_of_nonneg_right ha hR']

structure Calibration (s : Setup β) (S : ℝ) where
  κ : ℝ
  slope : Slope (10*s.δ) κ
  C : ℝ
  γ : ℝ
  dual : ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)), Traces w C γ hw hG
  K : ℝ
  E : ℝ
  F : ℝ
  α : ℝ
  large : 32*S ≤ F
  positive : 0 < F
  rate : 0 < α
  scaled : α*F ≤ β/2
  lower : 1 ≤ K
  bound : 0 ≤ E
  size : 2*sampleSize C γ (10*s.δ) κ ≤ K
  small : 2*sampleCharge C γ (10*s.δ) κ (4*s.M) ≤ K
  gain : ∀ {n τ : ℝ}, 0 ≤ n → Real.exp (-6*n) ≤ τ →
    ∀ R : ℝ, F*n/4 ≤ R →
      sampleError C γ (10*s.δ) κ (possibleDose (10*s.δ) (s.potential/τ)) *
        Real.exp (-(sampleRate γ κ)*(R/2)) ≤ E * Real.exp (-(4*α*R))

theorem calibration (S : ℝ) : Nonempty (Calibration s S) := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  obtain ⟨κ,hk⟩ := slope hd
  obtain ⟨C,γ,hc,hγ,h⟩ := sample_cost
  let L := sampleRate γ κ
  have hL : 0 < L := sampleRate_pos hγ hk.1
  let F := max (32*S) (192/L)
  have hF : 0 < F := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let α := min (L/16) (β/2/F)
  have hb := s.beta
  have ha : 0 < α := lt_min (by positivity) (by positivity)
  have h₀ : 16*α ≤ L :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 16)).mp (min_le_left _ _)
  have h₁ : 192 ≤ L*F := (div_le_iff₀' hL).mp (le_max_right _ _)
  let k := 2*sampleSize C γ (10*s.δ) κ
  let l := 2*sampleCharge C γ (10*s.δ) κ (4*s.M)
  let E := sampleError C γ (10*s.δ) κ (possibleDose (10*s.δ) s.potential)
  refine ⟨⟨κ,hk,C,γ,(fun {_} hw hu hπ {_} hG => h hw hu hπ hG),max 1 (max k l),E,F,α,
    le_max_left _ _,hF,ha,(le_div_iff₀ hF).mp (min_le_right _ _),
    le_max_left _ _,sampleError_pos hc.le hd (possibleDose_pos hd s.bound) γ κ,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),?_⟩⟩
  intro n τ hn ht R hR
  exact sample_envelope hd hc.le s.bound hn ht hF h₁ h₀ hR

end Critical.Shield.Alarm.Mass
