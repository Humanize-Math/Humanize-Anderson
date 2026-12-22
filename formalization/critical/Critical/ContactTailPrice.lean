import Critical.ContactTailKernel

/-! Payment of the fifty-eighth moment from a single tail test.
The charge tends to zero with the coupling. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option maxRecDepth 2200

def lossFactor (g : ℝ) := (g⁻¹)^(1/64:ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → UnitTorus × UnitTorus → ℂ} {g H U w K : ℝ}

theorem loss_ge_one (hg : 0 < g) (ht : g ≤ 1) : 1 ≤ lossFactor g :=
  Real.one_le_rpow ((one_le_inv₀ hg).mpr ht) (by norm_num)

theorem loss_paid (hg : 0 < g) (ht : g ≤ 1) : g * lossFactor g ^ 58 ≤ 1 := by
  have he : lossFactor g ^ 64 = g⁻¹ := by
    rw [lossFactor,← Real.rpow_mul_natCast (inv_nonneg.mpr hg.le)]
    norm_num
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (loss_ge_one hg ht)
    (by decide : 58 ≤ 64)) hg.le).trans_eq (by rw [he,mul_inv_cancel₀ hg.ne'])

private theorem scaled {X Y : ℝ} (hg : 0 < g) (hh : 1 ≤ H) (hy : 0 ≤ Y)
    (hf : g*H^58 ≤ 1) :
    (X*g)^2 * (1+H*Y)^58 ≤ X^2*(1+Y)^58*g := by
  have hp := zero_lt_one.trans_le hh
  have he : (1+H*Y)^58 ≤ ((1+Y)*H)^58 :=
    pow_le_pow_left₀ (by positivity) (by rw [add_mul,one_mul,mul_comm Y]; exact add_le_add_right hh _) _
  rw [mul_pow] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  have hn := mul_nonneg (mul_nonneg (sq_nonneg X)
    (pow_nonneg (show 0 ≤ 1+Y by positivity) 58)) hg.le
  exact le_trans (le_of_eq (by rw [mul_pow X,sq g]; ac_rfl))
    (mul_le_of_le_one_right hn hf)

theorem row_payment (hu : 0 ≤ U) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ K : ℝ, 1 ≤ K →
      (2*(32*U)^2*g)^2*(1+64*lossFactor g*U)^58 ≤ K/4 := by
  let X := 2*(32*U)^2
  let Y := 64*U
  have hh : Tendsto (fun g : ℝ => X^2*(1+Y)^58*g) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (X^2*(1+Y)^58)
  filter_upwards [hh.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with g hd hg ht
  intro K hk
  rw [show 64*lossFactor g*U = lossFactor g*Y by unfold Y; ring]
  exact (scaled (X := X) hg (loss_ge_one hg ht) (by unfold Y; positivity : 0 ≤ Y)
    (loss_paid hg ht)).trans (hd.trans (div_le_div_of_nonneg_right hk (by norm_num)))

theorem tail_envelope (hu : 0 ≤ U) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ {w K : ℝ}
      {F : Ω → UnitTorus × UnitTorus → ℂ}, 0 < w → 1 ≤ K →
      Measurable (Function.uncurry F) → TailRows Q F w g (lossFactor g) U →
      Nonempty (Envelope Q F g K) := by
  filter_upwards [row_payment hu,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with g h hg ht
  intro w K F hw hk hm he
  exact he.envelope hw hu hg (loss_ge_one hg ht) hm (h _ hk)

end Critical.Stay.Source
