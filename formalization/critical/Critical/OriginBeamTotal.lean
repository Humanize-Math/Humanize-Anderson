import Critical.OriginBeam

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTotalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTotalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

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
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


def Illuminated {P : ProbabilityMeasure Ω} (T₀ : Ω → Tape j) (S : Tape j → Op) (V : ℝ) :=
  ∀ f, Fourth P (fun z => S (T₀ z) f) (V*‖f‖^2)

theorem Local.total {Z₁ : H → H → Ω → ℂ}
    (h : Local P T₀ Z₁ w E D κ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (he : 0 ≤ E) (hk : 0 < κ) (ha : 0 ≤ A) (hs : SeparateTape P T₀ (D*w))
    (hr : ∀ f g, RMS P (Z₁ f g) (A*‖f‖*‖g‖/w^2))
    (hx : ∀ (b : Seed.Cover w) z, Z₁ unitVector unitVector z =
      ∑ i, ∑ j, Z₁ (slice b i unitVector) (slice b j unitVector) z)
    (hl : 32*D ≤ L) (hp : E*Real.exp (-(κ/64)*L) ≤ 256*A)
    (hm : 0 ≤ M₀) (hc : 12*(256*A)^2*(row L κ)^3 ≤ M₀^2) :
    Integrable (Z₁ unitVector unitVector) μ ∧ RMS P (centeredRead P (Z₁ unitVector unitVector)) M₀ := by
  obtain ⟨b⟩ := Seed.cover hw
  let Z₂ (i j : Fin b.n) := Z₁ (slice b i unitVector) (slice b j unitVector)
  have st (i j) : RMS P (Z₂ i j) (w^2*(256*A)) := by
    refine (hr _ _).weaken ((div_le_iff₀ (by positivity)).mpr ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (slice_unit b i hw) ha)
      (slice_unit b j hw) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hh : Separated P b Z₂ (256*A) E D κ := by
    refine ⟨hw,hu,by positivity,he,hk,hd,st,fun l k _ ru q =>
      h.far (site_probe hw b l) (site_probe hw b k) ru q,?_⟩
    intro l k a e R r' hv hv' hR
    obtain ⟨F,hF,hf⟩ := h.short (site_probe hw b l) (site_probe hw b k) r' hv
    obtain ⟨G,hG,hg⟩ := h.short (site_probe hw b a) (site_probe hw b e) r' hv'
    exact ⟨_,_,hs ((mul_pos hd hw).trans_le r') r' hR hF hG,hf,hg⟩
  have h₀ := hr unitVector unitVector
  exact ⟨h₀.int,h₀.center.meas,hm,h₀.center.energy.nn,h₀.center.energy.meas,
    h₀.center.energy.int,(hh.total hl hp (hx b)).trans hc⟩

theorem Beam.total (h : Beam S₁ w B D κ) (k : Beam S₂ w C D κ)
    (hm : Measurable T₀) (hu : w ≤ 1) (hk : 0 < κ) (hs : SeparateTape P T₀ (D*w))
    (hv : Illuminated (P := P) T₀ S₁ V) (hj : Illuminated (P := P) T₀ S₂ J)
    (ha : 0 ≤ A) (hp : V*J ≤ A^2) (hl : 32*D ≤ L)
    (he : 2*B*C*Real.exp (-(κ/64)*L) ≤ 256*A)
    (hx : 0 ≤ M₀) (hc : 12*(256*A)^2*(row L κ)^3 ≤ M₀^2) :
    let F z := couple w S₁ S₂ unitVector unitVector (T₀ z)
    Integrable F μ ∧ RMS P (centeredRead P F) M₀ := by
  have hw := h.lower
  have hb := h.cost
  have hb' := k.cost
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) h.radius
  refine (h.localized (P := P) k hm).total hw hu hd (by positivity) hk ha hs ?_ ?_ hl he hx hc
  · intro f g
    have H₀ := energy_pair (hv f) (hj g) (by positivity : 0 ≤ A*‖f‖*‖g‖) (by
      rw [mul_mul_mul_comm V, mul_pow (A*_), mul_pow A]
      exact mul_le_mul_of_nonneg_right hp (by positivity) |>.trans_eq (by ring))
    exact second_of H₀ (((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      (((h.measurable f).comp hm).prodMk ((k.measurable g).comp hm))).const_mul _)
      (fun z => couple_norm hw S₁ S₂ f g (T₀ z)) (by positivity) (le_of_eq (by field_simp))
  · intro b z
    simp_rw [couple,← Finset.mul_sum,← inner_sum,← sum_inner,← map_sum,slice_sum]

end Residual
end Critical.Trajectory.FirstContact.Outer

