import Critical.AnnulusFreeExterior
import Critical.AnnulusFreeExponential
import Critical.AnnulusFreeRecoveryScale

noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass Finset PAM4D
open scoped ENNReal FixedMass
local instance rareBoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 680000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {N θ ℓ B R H κ : ℝ} {v : View n N θ}
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator


local instance rareBoundaryVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
variable {A : ℝ}

def bufferConstant := 4*Real.exp 1*(256*decayVolume (show (0:ℝ) < 1 by norm_num)+1)*columnMass

private theorem buffer_fee (hn : 14688 ≤ N) (hh : 0 ≤ H) {e : ℝ} (he : 0 ≤ e)
    (hu : e ≤ N) :
    153*H/N^3 ≤ (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*e) := by
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have h₀ : N⁻¹ ≤ N^(-1/8:ℝ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h₁ := h₀.trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hn' (show (0:ℝ) ≤ 1/5000 by norm_num)))
  have h₃ : 2+4*e ≤ 6*N := by linarith
  calc
    _ ≤ 153*H/N^3 * (2+4*e) / (2+4*e) := by rw [mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ 153*H/N^3 * (6*N) / (2+4*e) := by gcongr
    _ ≤ N⁻¹*H/8/2 / (2+4*e) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ = 14688 * H / (N^2 * 16) := by field_simp; ring
        _ ≤ N * H / (N^2 * 16) := by gcongr
        _ = _ := by field_simp; ring
    _ ≤ _ := by gcongr


private theorem buffer_amount (hN : 1 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N)
    (hu : bufferConstant ≤ N) (hh : 0 ≤ H) (hw : (n:ℝ)*v.w ≤ N) :
    2 * (decayVolume (show (0:ℝ) < 1 by norm_num)*(A^2*t₀)^4 + (t₀)^4) *
      columnMass * v.w^2 * (2*Real.exp 1*(N^(-14:ℝ)*H)/(t₀)^6) ≤ 153*H/N^3 := by
  let D := decayVolume (show (0:ℝ) < 1 by norm_num)
  have hD : 0 ≤ D := decayVolume_nn _
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hc : 0 ≤ columnMass := sq_nonneg _
  have hp := zero_lt_one.trans_le hN
  have ht := hN.trans ha
  have hv := v.positive
  have he : 4*Real.exp 1*(D*A^8+1)*columnMass ≤ N*N^8 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
    have hb : D*A^8+1 ≤ (256*D+1)*N^8 := by
      have hh₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ht) ha' 8) hD
      rw [mul_pow] at hh₁
      linarith only [hh₁,one_le_pow₀ (n:=8) hN]
    change _ ≤ (4*Real.exp 1*(256*D+1)*columnMass)*_
    rw [mul_right_comm (4*Real.exp 1*(256*D+1)) columnMass, mul_assoc (4*Real.exp 1) (256*D+1)]
    gcongr
  rw [Real.rpow_neg hp.le,show (14:ℝ) = (↑(14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ = (4*Real.exp 1*(D*A^8+1)*columnMass) * ((n:ℝ)*v.w)^2 * ((N^14)⁻¹*H) := by
      unfold D
      field_simp
      ring
    _ ≤ (N*N^8)*N^2*((N^14)⁻¹*H) := by gcongr
    _ = H/N^3 := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

theorem exterior_buffer {F : Ω → K}
    (hn : 14688 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N)
    (hbig : 4*N^260 ≤ Real.exp N) (ho : (n:ℝ) ≤ Real.exp (2*A))
    (hk : bufferConstant ≤ N) (hh : 0 ≤ H)
    (hu : v.envelope ≤ N) (hw : (n:ℝ)*v.w ≤ N)
    (ht : ∀ t : S, ℓ * (t₀) < dist t.1 t.2 →
      eLpNorm (fun z => (v.kernel (F z) t).re) 128 μ ≤
        ENNReal.ofReal (2*((if dist t.1 t.2 ≤ A^2*(t₀) then N^(-14:ℝ)*H else Real.exp (-17*A)*H)/(t₀)^6))) :
    v.Exterior μ F ℓ ((N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope)) := by
  let r := 1/(n:ℝ)
  let ρ := fun p : S => Real.exp (-(1:ℝ)*(dist p.1 p.2/(A^2*r))) + r^4
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hN : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hA : 0 < A := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  have hD := decayVolume_nn (show (0:ℝ) < 1 by norm_num)
  refine ⟨ρ,decayVolume (show (0:ℝ) < 1 by norm_num)*(A^2*r)^4 + r^4,
    2*Real.exp 1*(N^(-14:ℝ)*H)/r^6, hρ,fun _ => by unfold ρ;positivity,
    by positivity,by positivity,?_,?_,?_, (buffer_amount hN ha ha' hk hh hw).trans
      (buffer_fee hn hh v.envelope_nn hu)⟩
  · intro x
    have hc : Continuous (fun y : UnitTorus => Real.exp (-(1:ℝ)*(dist x y/(A^2*r)))) := by fun_prop
    unfold ρ
    rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add (decayVolume_bound (by norm_num) (by positivity) x) le_rfl
  · intro x
    have hc : Continuous (fun y : UnitTorus => Real.exp (-(1:ℝ)*(dist x y/(A^2*r)))) := by fun_prop
    unfold ρ
    simp_rw [dist_comm _ x]
    rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add (decayVolume_bound (by norm_num) (by positivity) x) le_rfl
  intro p h
  have h' : ℓ * r < dist p.1 p.2 := lt_of_not_ge h
  refine (ht p h').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [←mul_div_assoc,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs with he
  · have hs : 1 ≤ Real.exp 1 * ρ p := by
      unfold ρ
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pow_nonneg hr.le 4)) (Real.exp_pos _).le)
      rw [←Real.exp_add,Real.one_le_exp_iff]
      linarith only [div_le_one_of_le₀ he (show 0 ≤ A^2*r by positivity)]
    calc
      _ ≤ 2*(N^(-14:ℝ)*H)*(Real.exp 1 * ρ p) := le_mul_of_one_le_right (by positivity) hs
      _ = _ := by ring
  have he' : Real.exp (-17*A) ≤ N^(-14:ℝ)*r^4 := by
    have hx : N^14 ≤ Real.exp N :=
      (pow_le_pow_right₀ hN (by decide : 14 ≤ 260)).trans
        (by linarith only [hbig,pow_nonneg hp.le 260])
    have hy : Real.exp (-N) ≤ N^(-14:ℝ) := by
      rw [Real.exp_neg,Real.rpow_neg hp.le,
        show (14:ℝ) = (↑(14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact inv_anti₀ (by positivity) hx
    have hz : Real.exp (-(2*A)) ≤ r := by
      rw [Real.exp_neg]
      exact (inv_anti₀ hn' ho).trans_eq (one_div _).symm
    exact (le_trans (by rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]; push_cast; linarith)
      (mul_le_mul hy (pow_le_pow_left₀ (Real.exp_pos _).le hz 4) (by positivity) (by positivity)))
  have ht₁ := (he'.trans (mul_le_mul_of_nonneg_left
    (show r^4 ≤ ρ p from le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)))
  have ht₂ : Real.exp (-17*A) ≤ Real.exp 1 * (N^(-14:ℝ)*ρ p) :=
    ht₁.trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans ht₁) (Real.one_le_exp_iff.mpr zero_le_one))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₂ hh) zero_le_two).trans_eq (by ring)

end Critical.Tangent.FreeSum.View
