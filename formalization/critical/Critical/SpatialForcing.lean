import Critical.SpatialRead

/-! Initial estimates for the actual screened resolvent on bounded
sources, including all heat regularizations of the L² unit ball. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

variable {c : ℝ}

theorem top_forcing (Z : Type) [MeasurableSpace Z] (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w Method.heatCost →
      ∀ f : UnitTorusL2, (∀ᵐ x ∂ν, ‖f x‖ ≤ B/w^2) → Top y.b z (y.G z f) w ξ A := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := corr_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_green (Ω := Z) hd
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost) hγ
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := 2/β*(E*B)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨κ,max L (B+D*Real.exp κ*L),hκ,hl.trans (le_max_left _ _),?_⟩
  intro w hs G hG y z ha hS hv f hf
  let v := y.G z f
  have hw := hs.pos
  have h₀ (x) : W x w κ f ≤ E*B := by
    refine (he hw hs.unit (show 0*w ≤ κ/3 by linarith)
      (by positivity : 0 ≤ B/w^2) x _ ?_).trans_eq ?_
    · filter_upwards [hf] with p hz
      simpa [window] using hz
    · field_simp; ring
  have hm (x) : W x w κ v ≤ w^2*L :=
    (hg hw hs.unit hs.pi hG y z ha hS hv x f).trans ((mul_le_mul_of_nonneg_left (h₀ x)
      (by positivity : 0 ≤ 2/β*w^2)).trans_eq (by unfold L; ring))
  have hr := y.inverse z
  rw [Contact.T,ha] at hr
  refine ⟨hr.inDomain _,fun x => (hm x).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)),?_⟩
  have hv : y.b.A z ⟨y.G z f,hr.inDomain _⟩ =
      f - Screen.corr (matrixHeat G hG) (w^2) v := by
    rw [← hS,y.corr_eq,eq_sub_iff_add_eq]
    exact hr.apply_inverse _
  rw [hv]
  filter_upwards [Lp.coeFn_sub f (Screen.corr (matrixHeat G hG) (w^2) v),
    hc hw hs.unit hs.pi hκ hk hG v,hf] with x hx h₁ h₂
  rw [hx,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add h₂
    (h₁.trans (mul_le_mul_of_nonneg_left (hm x) (by positivity)))).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg w))
  exact le_of_eq (by field_simp; ring)

theorem top_heat (Z : Type) [MeasurableSpace Z] (hd : 0 < β) (h : 0 < c) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w Method.heatCost →
      ∀ t, c*w^2 ≤ t → t ≤ w^2 →
      ∀ u : UnitTorusL2, ‖u‖ ≤ 1 → Top y.b z (y.G z (heat y.a t u)) w ξ A := by
  obtain ⟨C,b,hC,hb,hsm⟩ := smooth
  obtain ⟨ξ,A,hi,hA,ht⟩ := top_forcing Z hd (div_nonneg hC h.le)
  refine ⟨ξ,A,hi,hA,?_⟩
  intro w hs G hG y z ha hS hv t hl hu u hn
  have hp := hs.pos
  have h₀ : 0 < c*w^2 := by positivity
  have h₁ := h₀.trans_le hl
  refine ht hs hG y z ha hS hv _ ?_
  rw [ha]
  filter_upwards [value_ae hG h₁ u] with x hx
  rw [← hx]
  refine ((hsm hp hs.unit hs.pi hb le_rfl).observe hG h₁ hu x u).trans ?_
  refine (mul_le_of_le_one_right (by positivity) ((W_ceiling hs hb.le x u).trans hn)).trans ?_
  exact (div_le_div_of_nonneg_left hC h₀ hl).trans_eq (by ring)

end Critical.Shield.Spatial
