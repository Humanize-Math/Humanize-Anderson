import Critical.OriginSlopeRoom
import Critical.OriginVelocityMoves
import Critical.TangentFourthFlat

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance duoPilotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance duoPilotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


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


/-- The spatial decomposition holds for any two Fourier characters.
Each sliced character has the same local norm bound as the constant mode. -/
theorem carrier_probe (hw : 0 < w) (b : Seed.Cover w) (l : Fin b.n) (k : PAM4D.Grid 4) :
    Probe w (b.center l) (slice b l (torusOperatorMode 1 k)) :=
  ⟨slice_inside b l _,Block.slice_mode hw b l k⟩

local notation "ε₀" => torusOperatorMode 1

theorem Local.carriers (l₀ l₁ : PAM4D.Grid 4) {Z₁ : H → H → Ω → ℂ}
    (h : Local P T₀ Z₁ w E D κ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (he : 0 ≤ E) (hk : 0 < κ) (ha : 0 ≤ A) (hs : SeparateTape P T₀ (D*w))
    (hr : ∀ f g, RMS P (Z₁ f g) (A*‖f‖*‖g‖/w^2))
    (hx : ∀ (b : Seed.Cover w) z, Z₁ (ε₀ l₀) (ε₀ l₁) z =
      ∑ i, ∑ j, Z₁ (slice b i (ε₀ l₀)) (slice b j (ε₀ l₁)) z)
    (hl : 32*D ≤ L) (hp : E*Real.exp (-(κ/64)*L) ≤ 256*A)
    (hm : 0 ≤ M₀) (hc : 12*(256*A)^2*(row L κ)^3 ≤ M₀^2) :
    Integrable (Z₁ (ε₀ l₀) (ε₀ l₁)) μ ∧ RMS P (centeredRead P (Z₁ (ε₀ l₀) (ε₀ l₁))) M₀ := by
  obtain ⟨b⟩ := Seed.cover hw
  let Z₂ (i j : Fin b.n) := Z₁ (slice b i (ε₀ l₀)) (slice b j (ε₀ l₁))
  have st (i j) : RMS P (Z₂ i j) (w^2*(256*A)) := by
    refine (hr _ _).weaken ((div_le_iff₀ (by positivity)).mpr ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Block.slice_mode hw b i l₀) ha)
      (Block.slice_mode hw b j l₁) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hh : Separated P b Z₂ (256*A) E D κ := by
    refine ⟨hw,hu,by positivity,he,hk,hd,st,fun l k _ ru q =>
      h.far (carrier_probe hw b l l₀) (carrier_probe hw b k l₁) ru q,?_⟩
    intro l k a e R r' hv hv' hR
    obtain ⟨F,hF,hf⟩ := h.short (carrier_probe hw b l l₀) (carrier_probe hw b k l₁) r' hv
    obtain ⟨G,hG,hg⟩ := h.short (carrier_probe hw b a l₀) (carrier_probe hw b e l₁) r' hv'
    exact ⟨_,_,hs ((mul_pos hd hw).trans_le r') r' hR hF hG,hf,hg⟩
  have h₀ := hr (ε₀ l₀) (ε₀ l₁)
  exact ⟨h₀.int,h₀.center.meas,hm,h₀.center.energy.nn,h₀.center.energy.meas,
    h₀.center.energy.int,(hh.total hl hp (hx b)).trans hc⟩

theorem Beam.carriers (l₀ l₁ : PAM4D.Grid 4) (h : Beam S₁ w B D κ) (k : Beam S₂ w C D κ)
    (hm : Measurable T₀) (hu : w ≤ 1) (hk : 0 < κ) (hs : SeparateTape P T₀ (D*w))
    (hv : Illuminated (P := P) T₀ S₁ V) (hj : Illuminated (P := P) T₀ S₂ J)
    (ha : 0 ≤ A) (hp : V*J ≤ A^2) (hl : 32*D ≤ L)
    (he : 2*B*C*Real.exp (-(κ/64)*L) ≤ 256*A)
    (hx : 0 ≤ M₀) (hc : 12*(256*A)^2*(row L κ)^3 ≤ M₀^2) :
    let F z := couple w S₁ S₂ (ε₀ l₀) (ε₀ l₁) (T₀ z)
    Integrable F μ ∧ RMS P (centeredRead P F) M₀ := by
  have hw := h.lower
  have hb := h.cost
  have hb' := k.cost
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) h.radius
  refine (h.localized (P := P) k hm).carriers l₀ l₁ hw hu hd (by positivity) hk ha hs ?_ ?_ hl he hx hc
  · intro f g
    have H₀ := energy_pair (hv f) (hj g) (by positivity : 0 ≤ A*‖f‖*‖g‖) (by
      rw [mul_mul_mul_comm V, mul_pow (A*_), mul_pow A]
      exact mul_le_mul_of_nonneg_right hp (by positivity) |>.trans_eq (by ring))
    exact second_of H₀ (((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      (((h.measurable f).comp hm).prodMk ((k.measurable g).comp hm))).const_mul _)
      (fun z => couple_norm hw S₁ S₂ f g (T₀ z)) (by positivity) (le_of_eq (by field_simp))
  · intro b z
    simp_rw [couple,← Finset.mul_sum,← inner_sum,← sum_inner,← map_sum,slice_sum]

theorem Resolution.carriers (l₀ l₁ : PAM4D.Grid 4) {N : ℝ} (h : Resolution D κ E A N L)
    (k₁ : Beam S₁ w B D κ) (k₂ : Beam S₂ w C D κ)
    (hm : Measurable T₀) (hu : w ≤ 1) (hk : 0 < κ) (hs : SeparateTape P T₀ (D*w))
    (hv : Illuminated (P := P) T₀ S₁ V) (hj : Illuminated (P := P) T₀ S₂ J)
    (hp : V*J ≤ A^2) (hb : B ≤ E) (hc : C ≤ E) :
    let F z := couple w S₁ S₂ (ε₀ l₀) (ε₀ l₁) (T₀ z)
    Integrable F μ ∧ RMS P (centeredRead P F) (N^(1/100:ℝ)*A/16) := by
  have h₁ := h.lower
  have h₂ := h.sample
  exact k₁.carriers l₀ l₁ k₂ hm hu hk hs hv hj h₁ hp h.limit
    (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hc k₂.cost
        (mul_nonneg (by norm_num) (k₁.cost.trans hb))) (by positivity)) h.small)
    (by positivity) h.price

theorem Invoice.carriers {N : ℝ} (l₀ l₁ : PAM4D.Grid 4) (h : Invoice P T₀ w D κ E A N L)
    (hf : Priced P T₀ w D κ E A S₁) (hg : Priced P T₀ w D κ E A S₂) :
    Charged P (fun z => couple w S₁ S₂ (ε₀ l₀) (ε₀ l₁) (T₀ z)) (N^(1/100:ℝ)*A/16) := by
  obtain ⟨_,hb,h₁⟩ := hf.bound
  obtain ⟨_,hc,h₂⟩ := hg.bound
  exact h.ready.carriers l₀ l₁ h₁ h₂ h.measurable h.small h.decay h.separate hf.fourth hg.fourth
    (le_of_eq (sq A).symm) hb hc

variable {Λ : Type} [MeasurableSpace Λ] {b₀ : Contact Λ δ} {u : Ω → Λ}
variable (h : Thin P b₀ u T w B C κ J L D)
include h

theorem Thin.carriers (l₀ l₁ : PAM4D.Grid 4) (he : 0 ≤ E)
    (hl : ∀ {i₁ i₂ i₃ i₄ : UnitTorus} {f₁ f₂ f₃ f₄ : H},
      Probe w i₁ f₁ → Probe w i₂ f₂ → Probe w i₃ f₃ → Probe w i₄ f₄ →
      dist i₁ i₂ ≤ L*w → dist i₃ i₄ ≤ L*w → 32*(L*w) ≤ dist i₁ i₃ →
      ∃ U V : Ω → ℂ, IndepFun U V (P : Measure Ω) ∧
      RMS P (fun z => entry b₀ u T f₁ f₂ z-U z) (w^2*priceRare J B C δ κ L E) ∧
      RMS P (fun z => entry b₀ u T f₃ f₄ z-V z) (w^2*priceRare J B C δ κ L E)) :
    (∫ z, ‖centeredRead P (entry b₀ u T (ε₀ l₀) (ε₀ l₁)) z‖^2 ∂μ) ≤
      variancePrice w B C δ κ J L D E := by
  have hw := h.frame.lower
  obtain ⟨p⟩ := Seed.cover hw
  let Z₀ (i j : Fin p.n) := entry b₀ u T (slice p i (ε₀ l₀)) (slice p j (ε₀ l₁))
  have hc := carrier_probe hw p
  have hh : AtRange P p Z₀ (priceRare J B C δ κ L D) (priceRare J B C δ κ L E) L :=
    ⟨hw,h.upper, priceRare_nn h.frame h.cost h.ext,priceRare_nn h.frame h.cost he,
      lt_of_lt_of_le (by norm_num) h.radius,
      fun i j => h.moment (hc i l₀) (hc j l₁),fun i j => h.far he (hc i l₀) (hc j l₁),
      fun i j k l => hl (hc i l₀) (hc j l₁) (hc k l₀) (hc l l₁)⟩
  apply hh.total
  intro z
  let Y : Op := 1-b₀.G (u z)*b₀.b.V (u z)
  have heq (f g : H) : entry b₀ u T f g z = ⟪Y f,T z (Y g)⟫_ℂ := rfl
  unfold Z₀
  simp_rw [heq, ← inner_sum,← map_sum,slice_sum,← sum_inner,← map_sum,slice_sum]

end Residual
end Critical.Trajectory.FirstContact.Outer



