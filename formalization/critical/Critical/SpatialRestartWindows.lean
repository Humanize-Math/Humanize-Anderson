import Critical.SpatialRestartOldPass
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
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




local instance spatialRestartWindowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartWindowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartWindowsVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

/-- The extra contribution still to be estimated is restricted to derivatives
of the inserted potentials.  No Green term or centered observation is charged
to this condition. -/
def WindowTest (j l o f n r : ℕ) (u H : ℝ) (X : TangentV) : Prop :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    ∃ E, MeasurableSet E ∧
      (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
      (∀ z ∉ E, z ∈ (h₀).safe (ind k)) ∧
      (∀ z ∉ E, Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
        (ind (k+1)) n f A) ∧
      d.WindowDifference hk.le X x (backWindows θ n r k) E (sensorRadius s l)
        (A^o*H/scaling w A (r₀) X) (Real.exp ((u-18)*A)) (Real.exp (-37*A))

def slotOfferWidth (θ : ℝ) (n r : ℕ) := 4*(slotLag θ n r+depth θ)+3

theorem window_select (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (n r : ℕ) (hr : 2 ≤ θ*r) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {C : ℝ} {j l f o a : ℕ} (_hj : j < Tangent.Radii.count N A θ),
      l ∈ between s N θ j → Regime C N θ →
      A^f * s.grid.t 0 < s.grid.t (l+1) →
      slotOfferWidth θ n r ≤ f → slotDepth θ n r ≤ f →
      slotOfferPower θ n r ≤ o → o+1 ≤ a →
      ∀ {u : ℝ}, historyExponent m + 61 ≤ u →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H → d.SlotReady X →
        (∀ i, j-(slotLag θ n r+depth θ) ≤ i → i ≤ j →
          d.physicalReadings.D i X ≤ A^(slotLag θ n r+depth θ)*H) →
        d.WindowTest j l o f n r u H X → d.SpreadHistory j l a u H X := by
  have hθ : 0 < θ := lt_of_not_ge (fun hn => by
    linarith only [hr,mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg (α:=ℝ) r)])
  filter_upwards [window_uniform W φ m B M θ n r,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (Room.startFactor B),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop (1024:ℝ))]
    with N hc hN hm hwide A s w d C j l f o a hj hl g ht hw hf ho ha u hu X H hH hs hd test
  have ha₀ := hN.trans d.fit.low
  have ha₁ : 1 ≤ A := by linarith
  have hσ : 0 < scaling w A (Tangent.Radii.radius N A θ 0) X :=
    Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hpow (m n : ℕ) (hmn : m ≤ n) :
      A^m*H/scaling w A (Tangent.Radii.radius N A θ 0) X ≤
      A^n*H/scaling w A (Tangent.Radii.radius N A θ 0) X :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ hmn) hH) hσ.le
  have hlate : slotLag θ n r+depth θ ≤ j := d.slot_late g hj hl (hm.trans d.fit.low) ht hw
  have hs₀ : slotLag θ n r+depth θ ≤ o := by unfold slotOfferPower at ho; omega
  intro k hk hkj hke x
  have hh (i : ℕ) (hi : i ∈ backWindows θ n r k) :
      d.physicalReadings.D i X ≤ A^(slotLag θ n r+depth θ)*H := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact hd i (by omega) (by omega)
  have hy := hc d hj hl hkj g (by omega) hH hs hh x
  have hy' := hy.mono (hpow _ _ ho) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (show historyExponent m+43 ≤ u-18 by linarith only [hu])
      s.pos.le)) le_rfl
  obtain ⟨E,he,hb,hg,hc',hv⟩ := test k hk hkj hke x
  obtain ⟨c⟩ := d.chosen_old g (hk:=hke) hN hwide hr hf (lo:=j-a) (by omega) he hb hg hc' hy' hv
  refine ⟨c.Y,c.localized.mono ?_ ?_ le_rfl le_rfl, c.bad,c.measurable,c.price,c.recovery⟩
  · refine (mul_le_mul_of_nonneg_right (show 2 ≤ A by linarith) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by rw [pow_succ];ring)) (hpow _ _ ha)
  · have hh : 2 ≤ Real.exp A := by linarith only [ha₀, Real.add_one_le_exp A]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
