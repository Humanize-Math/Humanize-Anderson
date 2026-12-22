import Critical.SpatialRestartRelay
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartProportionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartProportionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartProportionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartProportionVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

theorem Marked.mono {hk : k ≤ endIndex} {hi : i ≤ k} {b : d.Clearing hk hi}
    {a b₁ e a' b' e' : ℝ} (h : b.Marked X x ρ a b₁ e)
    (ha : a ≤ a') (hb : b₁ ≤ b') (he : e ≤ e') : b.Marked X x ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem wide_spacing (d : Board s w N θ M) (g : Regime C N θ)
    (hj : j < endIndex) (hl : l ∈ between s N θ j) (hk : k ≤ j) (ha : 1024 ≤ A) :
    A^2*(256*(Rk)) ≤ A^25*(sensorRadius s l/4) := by
  have hA := s.pos
  have hv := d.slot_radius_edge g hj hl hk
  unfold sensorRadius
  rw [show A^25*(Real.sqrt (s.grid.t (l+1))/A^20/4) =
      A^2*((A/4)*(A^2*Real.sqrt (s.grid.t (l+1)))) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [ha])
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (d.fit.pos (hk.trans hj.le)).le) (by positivity)) (sq_nonneg _)

theorem proportional (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k i : ℕ} {hk : k ≤ Tangent.Radii.count N A θ}
      {hi : i ≤ k} (b : d.Clearing hk hi) (X : TangentV) {ρ : ℝ},
      d.ThermalReserve 256 →
      ((d.site hk).S/(d.site (hi.trans hk)).S ≤ A^p) →
      d.Proximity (hi.trans hk) X ρ (Real.exp (-40*A)) →
      0 < ρ → ρ/4 ≤ 1 →
      (ν₀).real (d.room.self_of_nhds.safe (level s N θ i))ᶜ ≤
        Real.exp (-256*((historyExponent m+90)*A)) →
      A^2*(256*(A^2*Tangent.Radii.radius N A θ k)) ≤ A^25*(ρ/4) →
      ∀ x : UnitTorus, b.Marked X x ρ
        (A^((p+2)*5+123) * (d.physicalReadings.D i X/scaling w A (Tangent.Radii.radius N A θ 0) X))
        (Real.exp ((historyExponent m+42)*A)) (Real.exp (-38*A)) := by
  obtain ⟨g⟩ := leg_rule q
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/256 by norm_num))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((pulse_prices (p+2) (show 0 < g.κ/12 from div_pos g.hκ (by norm_num))
      g.hγ (Real.exp (g.κ/12)*g.L) (historyExponent m)).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1024:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hN A θ M s w d k i hk hi b X ρ hres hratio h hρ hρ' hs hv x
  have hA := s.pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  let R := Tangent.Radii.radius N A θ k
  have hR : 0 < R := d.fit.pos hk
  have hupper := (Real.log_le_iff_le_exp hR).mp (d.radius_upper hk)
  have he' := (mul_le_mul_of_nonneg_left hupper (sq_nonneg A)).trans he
  have hwide : 256*(A^2*R) ≤ 1 := by linarith only [he']
  have hu : 256*R ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hR.le (by nlinarith only [ha] : 1 ≤ A^2))
    (by norm_num : (0:ℝ) ≤ 256)).trans hwide
  have hl : Alarm.Thermal.Slender (Real.log R) := by
    unfold Alarm.Thermal.Slender
    rw [Real.exp_log hR]
    exact ⟨by linarith only [hu,hR],(mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 256) hR.le).trans hu⟩
  have hr' : (256*R)^2/(d.site (hi.trans hk)).S ≤ A^(p+2) := by
    rw [mul_pow,← d.site_time hk,mul_div_assoc,pow_add,mul_comm (A^p)]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [ha]) _)
      hratio (div_nonneg (d.site hk).positive.le (d.site (hi.trans hk)).positive.le)
      (sq_nonneg A)
  have hz : (256*R)^2 ≤ 1 := by nlinarith only [hu,hR]
  obtain ⟨hp,hu',hv'⟩ := hc rfl hz (d.restart_floor (hi.trans hk) hN) hr'
  rw [show A^2*(A^2*(256*R)) = A^2*(256*(A^2*R)) by ring] at hp hv'
  refine (b.relay g hres (by linarith only [ha]) hf hl hwide h hρ hρ' hs
    (Real.exp_pos _).le x (by positivity) hv).mono ?_ ?_ hv'
  · obtain ⟨hp₀⟩ := d.panel hres (hi.trans hk) X
    simp only [←mul_assoc] at hp ⊢
    exact mul_le_mul_of_nonneg_right hp (hp₀.low (0,0)).pos
  · simp only [←mul_assoc] at hp ⊢
    refine (mul_le_mul_of_nonneg_right (hp.trans hu') (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
