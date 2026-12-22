import Critical.TangentDuoTrace
import Critical.TangentSlotNearAmount
import Critical.TangentThermalPreold
import Critical.TangentThermalPrechoice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

theorem terminal_row_cost (r : s.Shot y) {D t : ℝ}
    (hy : HeatRows μ (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y)
    (hκ : 0 < κ) (hu : A^2*Real.exp t ≤ 1) (hD : 0 ≤ D)
    {F G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (h.contact r.bound r.arc).positive) (F z) x (A^2*Real.exp t)
      κ (D*A/(h.contact r.bound r.arc).S^2))
    (hG : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (h.contact r.bound r.arc).positive) (G z) y (A^2*Real.exp t)
      κ (D*A/(h.contact r.bound r.arc).S^2)) :
    Capped μ 128 (b.earlierRead k X v a r F G)
      ((D^2*radialCost hκ)*A^10*(radiusTime t/(h.contact r.bound r.arc).S)^5*Y/radiusTime t^3) := by
  let o := h.contact r.bound r.arc
  have hv := o.positive
  have ha := s.pos
  have hr : 0 < A^2*Real.exp t := by positivity
  have he : 0 ≤ D*A/o.S^2 := by positivity
  have hz := hy.tested hκ hr hu he he hF hG
  have hb : o.base^2 ≤ o.S^2 := by
    apply pow_le_pow_left₀ o.base_pos.le
    rw [o.base_eq]
    linarith only [Real.add_one_le_exp (-o.S)]
  refine (hz.weighted (g := b.earlierRead k X v a r F G) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    unfold earlierRead
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg o.positive.le _),
        ← mul_assoc,show o.S⁻¹*o.S^3 = o.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change o.S⁻¹*(D*A/o.S^2*(D*A/o.S^2)*(radialCost hκ*(A^2*Real.exp t)^4*Y)) ≤
      D^2*radialCost hκ*A^10*(radiusTime t/o.S)^5*Y/radiusTime t^3
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)


omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
private theorem room_column {R κ L e s : ℝ} {hs : 0 < s} {x : UnitTorus}
    {F : (ℕ → Ω) → H₀} (hr : 0 < R) (hu : R ≤ 1) (hk : 0 < κ)
    (h : ∀ᵐ z ∂μ, ∃ f, LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*e) :
    ∃ G : (ℕ → Ω) → H₀, (∀ᵐ z ∂μ, LocalLeg hs (G z) x R κ L) ∧
      ∀ᵐ z ∂μ, ‖G z‖ ≤ L ∧ ‖F z - G z‖ ≤ L*e := by
  classical
  let p := fun z f => LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*e
  let G := fun z => if h : ∃ f, p z f then h.choose else 0
  have hh : ∀ᵐ z ∂μ, p z (G z) := by
    filter_upwards [h] with z hz
    dsimp only [G];rw [dif_pos hz]
    exact hz.choose_spec
  exact ⟨G,hh.mono fun _ h => h.1,hh.mono fun _ h => ⟨h.1.bound hr hu hk.le,h.2⟩⟩


variable {b}

theorem EarlierSize.transported (hV : b.EarlierSize k X v a H c)
    (r : s.Shot y) (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    {D t : ℝ} (hd : 0 < D) (hk : 0 < κ) (hg : 0 < γ)
    (hμ : μ ≤ ν₀)
    (hy : HeatRows μ (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y)
    (hu : A^2*Real.exp t ≤ 1)
    {F G : Z₀ → H₀} {x y₁ : UnitTorus}
    (hF : ∀ᵐ z ∂μ, ∃ g, LocalLeg (warm_pos (h.contact r.bound r.arc).positive) g x (A^2*Real.exp t)
      κ (D*A/(h.contact r.bound r.arc).S^2) ∧ ‖F z-g‖ ≤ D*A/(h.contact r.bound r.arc).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂μ, ∃ g, LocalLeg (warm_pos (h.contact r.bound r.arc).positive) g y₁ (A^2*Real.exp t)
      κ (D*A/(h.contact r.bound r.arc).S^2) ∧ ‖G z-g‖ ≤ D*A/(h.contact r.bound r.arc).S^2*Real.exp (-(γ*A^2))) :
    Capped μ 128 (b.earlierRead k X v a r F G)
      ((D^2*radialCost hk)*A^10*(radiusTime t/(h.contact r.bound r.arc).S)^5*Y/radiusTime t^3 +
        crossFee A c D γ (h.contact r.bound r.arc).S*H) := by
  have ha := s.pos
  have he : 0 < A^2*Real.exp t := by positivity
  obtain ⟨F',hf,hh⟩ := room_column he hu hk hF
  obtain ⟨G',hg',hh'⟩ := room_column he hu hk hG
  have hb := b.terminal_row_cost r hy hk hu hd.le hf hg'
  have hc := hV.cross r hr hβ hg hμ hh hh'
  refine hb.split hc (by decide) ?_
  filter_upwards with z
  have h₀ := norm_add_le (b.earlierRead k X v a r F' G' z)
    (b.earlierRead k X v a r F G z - b.earlierRead k X v a r F' G' z)
  rwa [add_sub_cancel] at h₀


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
