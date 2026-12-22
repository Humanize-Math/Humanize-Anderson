import Critical.TangentThermalPreladder
import Critical.TangentThermalPreselect
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPrecoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1850000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


def oldPower (r : ℕ) := 1 + 10 + (4*(r+2))*5 + (r+1) + 1

theorem reduced_price {E B₀ Z S T : ℝ} {r : ℕ}
    (hB : B₀ ≤ A) (hn : 2 ≤ A) (hS : 0 < S) (hT : 0 < T) (ht : T ≤ 1) (hH : 0 ≤ H)
    (hz : 0 ≤ Z) (hD : Z ≤ A^(r+1)*H) (hE : E ≤ 1) (hR : T ≤ A^(4*(r+2))*S) :
    B₀*A^10*(T/S)^5*Z/T^3 + E*H ≤ A^(oldPower r)*H/T^3 := by
  let k := 1 + 10 + (4*(r+2))*5 + (r+1)
  have ha : 1 ≤ A := by linarith only [hn]
  have hw := zero_lt_one.trans_le ha
  have hh : T/S ≤ A^(4*(r+2)) := (div_le_iff₀ hS).mpr hR
  have hz' : B₀*A^10*(T/S)^5*Z ≤ A^k*H := by
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ A^10))
      (pow_le_pow_left₀ (by positivity : 0 ≤ T/S) hh 5) (by positivity)
      (by positivity)) hD hz (by positivity)).trans_eq ?_
    unfold k
    rw [pow_add,pow_add,pow_add,pow_one,pow_mul A (4*(r+2))]
    ring
  have he : E*H ≤ A^k*H/T^3 := by
    have hu := mul_le_mul_of_nonneg_right (hE.trans (one_le_pow₀ (n:=k) ha)) hH
    exact hu.trans (le_div_self (by positivity) (by positivity) (pow_le_one₀ hT.le ht))
  refine (add_le_add (div_le_div_of_nonneg_right hz' (by positivity : 0 ≤ T^3)) he).trans ?_
  change _ ≤ A^(k+1)*H/T^3
  rw [←two_mul,←mul_div_assoc,pow_succ]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ A^k*H)).trans_eq (by ring))
    (by positivity)

theorem thin_large :
    ∀ᶠ A : ℝ in atTop, ∀ {t : ℝ}, t ≤ -A/100 → A^2*Real.exp t ≤ 1 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) (1/100) (by norm_num)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A ha t h
  rw [Real.rpow_natCast] at ha
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h] :
    t ≤ -(1/100)*A)) (sq_nonneg _)).trans ha

def OldPrices (c : ℝ) (r : ℕ) : Prop :=
  ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ x X : TangentV, ∀ {j : ℕ} (hj : j+2 ≤ endIndex) {i : ℕ} (hi : i ≤ j),
    j ≤ i+r →
    let z := h.geometry d.fit hg hq
    let P₀ := z.budget h.ready
    let H := d.request P₀ z.size x X (j+1)
    d.Scalable X H c → ∀ {l : ℕ} (hl : l ≤ s.grid.k), indices (j+1) ≤ l →
      ∀ {t : ℝ} (ht : t ∈ s.grid.arc l), t ∈ Icc (rtime (j+1)) (rtime (j+2)) →
      ∀ (p : Ends) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (ν₀).restrict ((h₀).safe l) →
      let hi' : i ≤ endIndex := hi.trans (by omega)
      (∀ᵐ z ∂μ, d.absent hi' l t p z) →
      Capped μ 128 (d.oldMark hi' X ((h₀).contact hl ht) p)
        (A^(oldPower r)*H/(radiusTime t)^3)

theorem old_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) (r : ℕ), d.OldPrices (C:=C) c r := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := earlier q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A θ M C s w d r hr hg hq x X j hj i hi hi' z p H hs l hl hu t ht h₁ u μ _ hμ hi₁ hv
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans d.fit.low)
  have hh : t ≤ -A/100 := by
    have he := ((Real.le_log_iff_exp_le (d.fit.pos hj)).mp h₁.2).trans (d.fit.brackets hj).2
    exact (Real.exp_le_exp.mp he).trans (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) d.fit.width.le))
  have hl' : level s N θ i ≤ l :=
    (d.level_le (Nat.le_of_succ_le hj) (Nat.le_succ_of_le hi) hr).trans hu
  have ha : 2 ≤ A := by linarith only [hn'.trans d.fit.low]
  obtain ⟨hs₁,hs₂⟩ := d.fee_ratio hr hj hi hi' h₁
  have he := h d hi₁ X hs (h₂ s) hβ ha hl' hl ht (d.narrow hn' hj h₁.2) (h₄ hh) hs₁ u
    (hμ.trans (Measure.restrict_mono (Shot.later_safe d.room.self_of_nhds hl') le_rfl)) hv
  have hD := d.price_lag hr hg hq x X (Nat.le_of_succ_le hj)
    (r:=r+1) (Nat.le_succ_of_le hi) (by omega)
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((d.charge_nn _ X).trans hD)
    (pow_pos s.pos (r+1))
  have ha₁ : radiusTime t ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (d.narrow hn' hj h₁.2).1
  have hx := s.scheduled d.fit d.small hi₁
  have ht' : (d.site hi₁).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A θ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ s).2.2 d.room.self_of_nhds hx.bound hx.arc).start
  exact he.mono (reduced_price (hn''.trans d.fit.low) ha (d.site hi₁).positive
    (Alarm.Mass.pos t) ha₁ hH (d.charge_nn _ X) hD (h₃ (d.site hi₁).positive ht') hs₂)

end Board
end Gauge
end Critical.Shield.Method.Vary
