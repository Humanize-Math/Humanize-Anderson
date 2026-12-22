import Critical.AnnulusFreeExterior
import Critical.AnnulusFreeExponential
import Critical.AnnulusFreeRecoveryScale

noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass Finset PAM4D
open scoped ENNReal FixedMass
local instance whirlTailCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {N θ ℓ B R H κ : ℝ} {v : View n N θ}
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator

/-- Only the dimensionless old kernel on the complement of the retained
band enters the test. The heat cost of both columns is deterministic. -/
theorem exterior_exp {F : Ω → K}
    (hκ : 0 < κ) (hn : 64 ≤ N) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hu : v.envelope ≤ N) (hw : (n:ℝ)*v.w ≤ N)
    (hb : decayVolume hκ * columnMass * B * Real.exp (-κ*ℓ) ≤ H / N^7)
    (ht : ∀ t : S, ℓ * (t₀) < dist t.1 t.2 →
      eLpNorm (fun z => (v.kernel (F z) t).re) 128 μ ≤
        ENNReal.ofReal (B / (t₀)^6 * Real.exp (-(2*κ)*(dist t.1 t.2 / (t₀))))) :
    v.Exterior μ F ℓ ((N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope)) := by
  let t := 1/(n:ℝ)
  let ρ := fun p : S => Real.exp (-κ*(dist p.1 p.2/t))
  have hD := decayVolume_nn hκ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hN : 0 < N := by linarith
  have ht' : 0 < t := by unfold t; positivity
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  refine ⟨ρ,decayVolume hκ*t^4, B/t^6 * Real.exp (-κ*ℓ),hρ,fun _ => Real.exp_pos _,
    by positivity,by positivity,decayVolume_bound hκ ht',?_,?_,?_⟩
  · intro x
    unfold ρ
    simp_rw [dist_comm _ x]
    exact decayVolume_bound hκ ht' x
  · intro p hp
    have hh' : ℓ * t < dist p.1 p.2 := lt_of_not_ge hp
    refine (ht p hh').trans (ENNReal.ofReal_le_ofReal ?_)
    unfold ρ
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h := (lt_div_iff₀ ht').mpr hh'
    unfold t at *
    linarith only [mul_le_mul_of_nonneg_left h.le hκ.le]
  · have hw' := v.positive
    refine le_trans ?_ (scaled_fee hn hh v.envelope_nn hu)
    calc
      _ = 2 * ((n:ℝ)*v.w)^2 * (decayVolume hκ * columnMass * B * Real.exp (-κ*ℓ)) := by
        unfold t; field_simp; ring
      _ ≤ 2 * N^2 * (H/N^7) := by
        have hc : 0 ≤ columnMass := sq_nonneg _
        gcongr
      _ = 2*H/N^5 := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num

end Critical.Tangent.FreeSum.View
