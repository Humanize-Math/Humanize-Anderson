import Critical.SpatialRestartTerminal
import Critical.SpatialRestartBundled
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartChargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartChargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartChargeVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


def Multiply (q : Plan β) (m : Method q.setup) (D : ℝ) :=
  2*D^2*q.setup.M*q.setup.loss.K*responseGain m

def feed (f n : ℕ) (Q A : ℝ) := Q * A^(f+1) * (A^(f+2))^(6*n+7)
def bill (f n : ℕ) (Q A : ℝ) := feed f n Q A * A^(3*f+12)
def recess (f n : ℕ) (Q D γ η A : ℝ) :=
  let H := 2*D^2 * Real.exp (-(γ*(A/2)^2))
  bill f n Q A * H + feed f n Q A * (4*Real.exp (-η*A)) + H

private theorem factor (f n : ℕ) (D γ η A σ Y Z M K u : ℝ) :
    let Q := 2*D^2*M*K*u
    let B := D^2*Real.exp (-(γ*(A/2)^2))
    2*D^2*(M*A^f*((K*A)*(u * monitor A η (σ*Z) (σ*Y+B*(2*(σ*Z))) f n)))+
        B*(2*(σ*Z)) =
    σ * (bill f n Q A * Y + recess f n Q D γ η A * Z) := by
  intro Q B
  dsimp only [Q,B,recess,bill,feed,monitor]
  rw [pow_succ A f]
  ring

def Watched (d : Board s w N θ M) {k i : ℕ} (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (x : UnitTorus) (E : Set (ℕ → Ω)) (ρ a₁ a₂ e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind k) → z ∉ E →
      d.DeepVacant hk hi z x → ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.oldDifference hk hi X z p‖ ≤ scaling w A (r₀) X * ‖Y z‖

theorem charge {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    {C₀ : ℝ} (g : Regime C₀ N θ)
    (ha : 512 ≤ A) (hl : M*Real.log N + 1 ≤ A^2) (hu : rad k^2 ≤ A^f * (d.site (hi.trans hk)).S)
    {D' u : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow s f n u K η C ε D' κ l)
    (hc : ∀ z ∉ E, Cloud.CompactPast s.grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg (d.site hk) z x (A/2) D γ)
    (hw' : ∀ z x, WarmLeg b.face z x (A/2) D γ)
    (hr : d.ThermalReserve 256)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N)
    (hg : (s.grid.k:ℝ) ≤ Real.exp A)
    (hm : b.Marked X x ρ a₁ a₂ r₁) :
    let Q := Multiply q m D
    Watched d hk hi X x E ρ (bill f n Q A * a₁) (bill f n Q A * a₂)
      (bill f n Q A*r₁ + recess f n Q D γ η A * Real.exp ((historyExponent m+45)*A)) := by
  intro Q
  obtain ⟨Y,hY,hy⟩ := hm
  obtain ⟨Z,hZ,hz⟩ := b.bundled hr X hf hN hg
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hA := s.pos
  have hq : 0 ≤ Q := by
    have hh := q.setup.nonneg
    have hh' := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans s.grid.count) hA
    have := responseGain_nonneg m
    unfold Q Multiply
    positivity
  have h₁ : 0 ≤ bill f n Q A := by unfold bill feed; positivity
  have h₂ : 0 ≤ recess f n Q D γ η A := by
    have h₃ : 0 ≤ feed f n Q A := by unfold feed; positivity
    unfold recess
    dsimp only
    positivity
  have h₄ := hY.pulse (hZ.limit (by decide : 128 ≤ 256)) h₁ h₂
  rw [mul_zero] at h₄
  have hcomp := hu.trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (d.site (hi.trans hk)).positive.le (by norm_num : (1:ℝ) ≤ 4)).trans
      b.time) (pow_nonneg hA.le _))
  refine ⟨_,h₄,?_⟩
  filter_upwards [hy,hz,d.supply_follows hd (hi.trans hk) X g (d.restart_level_open hk).le,
    b.withheld hd hs X g hD hγ hw',b.terminal X g ha hl hu hD hγ hw]
    with z hY' hZ' hF hW hT hsafe hex hv p hcube
  let V := (scaling w A (r₀) X)*‖Y z‖ + D^2*Real.exp (-(γ*(A/2)^2))*(2*((scaling w A (r₀) X)*‖Z z‖))
  have hV : 0 ≤ V := by unfold V; positivity
  have hshift : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.shifted X z) p‖ ≤ V := by
    intro p hp
    refine (hY' hsafe hv p hp).trans (add_le_add le_rfl ((hW hsafe x hv p hp).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    exact hZ'.gap (Finset.mem_Icc.mpr ⟨b.old.le,b.recent.le⟩)
      (d.supplied_at (hi.trans hk) (hi.trans hk) X)
  have hm : 0 ≤ monitor A η ((scaling w A (r₀) X)*‖Z z‖) V f n := by unfold monitor; positivity
  refine (hT hsafe _ hZ' x _ (mul_nonneg (responseGain_nonneg m) hm)
    (fun _ hj _ hy => b.watch hd hs X ha hcomp he hb hp (hc z hex) hv (hF hsafe) hZ' hV hshift hj hy) p hcube).trans ?_
  exact (le_of_eq (factor f n D γ η A (scaling w A (r₀) X) ‖Y z‖ ‖Z z‖ q.setup.M q.setup.loss.K (responseGain m))).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hσ.le)
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
