import Critical.TangentThermalTested

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalRawTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


open Tangent.Even
open Shot.Thermal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus

def raw (σ : ℝ) (X : Bloc) (u : PT) (z : ℕ → Ω) :=
  let v := forward σ w.2.1.2.1 X
  let a := h.contact p.bound p.arc
  (-⟪a.G z (markedSource a u.1),
    (insertion a z v.2.1 + (h.tangentJet j z v)*a.G z) (markedSource a u.2)⟫_ℂ)

theorem raw_eq (σ : ℝ) (X : Bloc) (u : PT) (z : ℕ → Ω) :
    let a := Aperture.full (h.contact p.bound p.arc)
    p.raw h σ X u z =
      (((c₀).base^2:ℝ):ℂ)*⟪cooled a (c₀) u.1 z,
        p.forwardMap h σ z X (cooled a (c₀) u.2 z)⟫_ℂ :=
  Aperture.reduce (h.contact p.bound p.arc) z (forward σ w.2.1.2.1 X).2.1
    (fun z => h.tangentJet j z (forward σ w.2.1.2.1 X)) u

theorem raw_price (hd : 0 < β) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
      {A B y σ K : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
      (p : s.Optic y j) (h : s.Room w) {X : Bloc}, Alarm.Thermal.Slender y →
      (∀ᶠ u in 𝓝 w, s.Room u) → p.PaidBlock h σ X K → ∀ u : PT,
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe j)) 128 (p.raw h σ X u)
          (B₀*K/(radiusTime y)^3) := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Shot.cooled_price (div_pos hd (by norm_num : (0:ℝ)<4))
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨1024*C^2*radialCost hκ,
    mul_nonneg (by positivity) (radialCost_nn hκ),?_⟩
  intro Ω _ P W φ q m A B y σ K w s j p h X hs hw ht u
  let a := Aperture.full (h.contact p.bound p.arc)
  let b := p.contact h
  have ha : Alarm.Thermal.Slender (-a.s) := by
    change Alarm.Thermal.Slender (-(-y))
    rwa [neg_neg]
  have hw' : Real.exp (-a.s) = Real.exp y := by
    change Real.exp (-(-y)) = _
    rw [neg_neg]
  have hy : a.S = radiusTime y := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have he : b.S = a.S/4 := Aperture.half_size _
  have hv := b.positive
  have hh (x : UnitTorus) (z : ℕ → Ω) :
      Board.LocalLeg (warm_pos b.positive) (cooled a b x z) x (Real.exp y) κ (C/b.S^2) := by
    rw [← hw']
    exact hf a b h.cube rfl rfl ha (by rw [he]; linarith) z
      (h.prior_prepared p.bound p.arc (Real.exp_pos _) rfl z) x
  have hD : 0 ≤ C/b.S^2 := by positivity
  have hz := ht.pair hw (F := cooled a b u.1) (G := cooled a b u.2)
    hκ (Real.exp_pos y) hs.1 hD (.of_forall (hh u.1)) (.of_forall (hh u.2))
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := p.raw h σ X u) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    have eq := p.raw_eq h σ X u z
    dsimp only at eq
    rw [eq]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(C/b.S^2*(C/b.S^2)*(radialCost hκ*Real.exp y^4*K)) ≤ _
    rw [he,hy]
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)

end Optic
end Gauge
end Critical.Shield.Method.Vary

