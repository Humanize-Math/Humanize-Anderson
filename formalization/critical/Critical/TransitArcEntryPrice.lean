import Critical.TransitArcRealSpread

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance prefixInitialRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance prefixInitialRowTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R : ℝ} {a₀ b₀ : UnitTorus} {T₀ : Ω → Tape j}
open Shield.Method.Vary.Gauge

variable {N : ℝ} {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ} {Y : Ω → ℝ}

def localEntry (T : Ω → Op) (f g : H) (z : Ω) : ℂ := ⟪f,T z g⟫_ℂ

theorem Local.separate_entry (hl : Local P T₀ (localEntry T) w E D κ)
    (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D) (he : 0 ≤ E) (hk : 0 < κ)
    (hs : SeparateTape P T₀ (D*w)) (hm : 0 ≤ M₀)
    (hm' : ∀ {x y : UnitTorus} {f g : H}, Probe w x f → Probe w y g →
      RMS P (localEntry T f g) (w^2*M₀)) (b : Seed.Cover w) :
    Separated P b (fun i j => localEntry T (slice b i unitVector) (slice b j unitVector))
      M₀ E D κ := by
  refine ⟨hw,hu,hm,he,hk,hd,fun l k => hm' (site_probe hw b l) (site_probe hw b k),
    fun l k _ hr hh => hl.far (site_probe hw b l) (site_probe hw b k) hr hh,?_⟩
  intro l k a e R hr hv hv' hh
  obtain ⟨F,hF,hf⟩ := hl.short (site_probe hw b l) (site_probe hw b k) hr hv
  obtain ⟨G,hG,hg⟩ := hl.short (site_probe hw b a) (site_probe hw b e) hr hv'
  exact ⟨_,_,hs ((mul_pos hd hw).trans_le hr) hr hh hF hG,hf,hg⟩

theorem entry_price (hd : 0 < D) (hk : 0 < κ) (hc : 1 ≤ C) (J : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {w E : ℝ} {j : ℕ} {T₀ : Ω → Tape j} {T : Ω → Op} {Y : Ω → ℝ},
    0 < w → w ≤ 1 → 0 ≤ E → E ≤ J*N^n →
    SeparateTape P T₀ (D*w) → Local P T₀ (localEntry T) w E D κ →
    (∀ {x y : UnitTorus} {f g : H}, Probe w x f → Probe w y g →
      RMS P (localEntry T f g) (w^2*(C/N))) →
    (∀ᵐ z ∂μ, Y z = (localEntry T unitVector unitVector z).re) →
    firstSpread μ Y (N^(1/100:ℝ)) N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),read_distant J D n hk,read_row_final C κ]
    with N hn hl hr w E j T₀ T Y hw hu he hj hs ht hm hy
  have hp := zero_lt_one.trans_le hn
  have hC := zero_lt_one.trans_le hc
  obtain ⟨b⟩ := Seed.cover hw
  have hh := ht.separate_entry hw hu hd he hk hs (by positivity : 0 ≤ C/N) hm b
  obtain ⟨h₁,h₂⟩ := hl (show 1 ≤ N*(1/N) by rw [mul_one_div,div_self hp.ne'])
    (le_refl 1) hc hj
  rw [mul_one] at h₂
  have h₃ : C*(1/N)^2 ≤ C/N := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (by positivity : 0 ≤ 1/N) (div_le_self zero_le_one hn)) hC.le).trans_eq (by ring)
  refine hh.real_spread (X:=localEntry T unitVector unitVector) h₁ (h₂.trans h₃) ?_ hy ?_
  · intro z
    unfold localEntry
    simp_rw [← inner_sum,← map_sum,slice_sum,← sum_inner,slice_sum]
  have hb := hr (A:=Real.sqrt (1/N)) hn (show N ≤ 2*N by linarith only [hn])
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,mul_one] at hb
  refine hb.trans ?_
  rw [div_pow,← mul_div_assoc,mul_one]
  linarith only [sq_nonneg (N^(1/100:ℝ)/N)]

end Residual
end Critical.Trajectory.FirstContact.Outer
