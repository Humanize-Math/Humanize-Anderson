import PaperAlignment.CommonAnchorDecay

/-! The upper scale input for the measured kernel uses the same weighted resolvent estimate as the scalar response. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance commonAnchorHeatUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonAnchorHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

variable {J : ℝ}

open MatrixSmoothing
variable {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

theorem anchor_forcing (Z : Type) [MeasurableSpace Z] (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z) (p : Reference y),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w Method.heatCost →
      ∀ f : UnitTorusL2, (∀ᵐ x ∂ν, ‖f x‖ ≤ B/w^2) → Top y.b z (p.R z f) w ξ A := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := corr_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Reference.weighted_measurement_green (Ω := Z) hd
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost) hγ
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := 4/β*(E*B)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨κ,max L (B+D*Real.exp κ*L),hκ,hl.trans (le_max_left _ _),?_⟩
  intro w hs G hG y z p ha hS hv f hf
  let v := p.R z f
  have hw := hs.pos
  have h₀ (x) : W x w κ f ≤ E*B := by
    refine (he hw hs.unit (show 0*w ≤ κ/3 by linarith)
      (by positivity : 0 ≤ B/w^2) x _ ?_).trans_eq ?_
    · filter_upwards [hf] with p hz
      simpa [window] using hz
    · field_simp; ring
  have hm (x) : W x w κ v ≤ w^2*L :=
    (hg hw hs.unit hs.pi hG y z p ha hS hv x f).trans ((mul_le_mul_of_nonneg_left (h₀ x)
      (by positivity : 0 ≤ 4/β*w^2)).trans_eq (by unfold L; ring))
  have hr := p.inverse z
  refine ⟨hr.inDomain _,fun x => (hm x).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)),?_⟩
  have hv : y.b.A z ⟨p.R z f,hr.inDomain _⟩ =
      f - Screen.corr (p.heat) (w^2) v := by
    rw [← hS,y.corr_eq,eq_sub_iff_add_eq]
    exact hr.apply_inverse _
  rw [hv]
  filter_upwards [Lp.coeFn_sub f (Screen.corr (p.heat) (w^2) v),
    hc hw hs.unit hs.pi hκ hk p.cube v,hf] with x hx h₁ h₂
  rw [hx,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add h₂
    (h₁.trans (mul_le_mul_of_nonneg_left (hm x) (by positivity)))).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg w))
  exact le_of_eq (by field_simp; ring)

def anchorField {y : Contact (Space Ω) β} (p : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1)
    (x : UnitTorus) (z : Space Ω) :=
  p.R z (legSource p.heat hσ hu y.positive x)

theorem Scarce.anchor_heat_estimates (h : Scarce W₀ φ m B J A) :
    ∀ᶠ M : ℝ in atTop, ∀ (s : Method.Vary.Gauge W₀ φ m B M) {x : Trajectory.Body}
      {j : ℕ} {t : ℝ}, Trajectory.Body.Safe β J M x → Face (s.sample x) t j →
      Method.priorSafe (s.sample x) P j →
      Method.nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      ∀ y : Contact (Space Ω) β, Solution (s.sample x) j t y →
        ∀ (v : Reference y) (x₀ : UnitTorus), Estimate (Method.supply P) (anchorField v hσ hu x₀) (s.sample x).τ β M := by
  obtain ⟨ξ,E,hi,hE,hT⟩ := anchor_forcing (Space Ω) q.beta (maxSource_nn hσ)
  obtain ⟨c,hc,hs⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hc
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hH⟩ := hs (o.κ/6) o.γ p.d p.K (div_pos o.hk (by norm_num))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hH,modest o q ξ H,face_small q.beta,eventual_estimate q.beta o.hi.le
    (initial_nn o q.beta hE ξ) (H*priceFactor o q ξ) (2*gain o ξ)] with M hm hr hsm he
  intro s x j t hx hf hp hc y hy v x₀
  obtain ⟨hτ,hf',G,hG,h⟩ := face_data s hx hf hy hsm
  have hh : Modest o q ξ H (ticks (s.sample x)) := by
    rw [ticks,s.at_length]
    exact hr
  refine he _ _ _ (h.histories p (s.at_length x) hτ hh hi.le hE
    (anchorField v hσ hu x₀) ?_ (hm s hx hf hp hc))
  intro z
  have hw := h.small.shrink h.pos (by linarith only [h.pos])
  rw [←hf'.phase]
  refine hT hw hG y z v (hf'.symbol.trans h.symbol) hf'.time (hf'.ready z) _ ?_
  have hS : y.S ≤ 1 := hf'.time.trans_le (pow_le_one₀ hw.pos.le hw.unit)
  rw [←hf'.time]
  exact source_size v.heat hσ hu y.positive hS x₀

end Critical.Shield.Spatial
