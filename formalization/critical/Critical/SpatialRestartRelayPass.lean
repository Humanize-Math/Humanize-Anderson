import Critical.AnnulusFreePointPrecision
import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayMature
import Critical.SpatialRestartRelayEarly
import Critical.SpatialRestartRelayPaid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayPassSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayPassBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


def RelayPrevious (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ i, i+1 = j →
    d.GreenReadings X i (N^(1/100:ℝ)*H) (greenChoice q).κ ∧
    d.RelayRare X i H ∧
    ∀ (hi : i < endIndex) (p : Ends), eLpNorm (d.transferJump hi X p) 128 (d.pointLaw (i+1)) ≤
      ENNReal.ofReal (N^(-1/5:ℝ)*H)

local notation "rr" => (M*Real.log N*rad j)

theorem relay_pass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B)
    (a : PulseLensCharges q) (b : PulseInitial q)
    (hM : relayWidth a ≤ M) (hM' : 0 < M) (hθ : 0 < θ) (c : ℝ)
    (o : ℕ) (ho : 1 ≤ o) (hsize : relayThreshold b.γ o ≤ M) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      Regime C N θ → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      ∀ {X : TangentV} {H : ℝ}, 0 < H → d.Scalable X H c →
      d.room.self_of_nhds.Activation (level s N θ j)
        (Real.exp (-A/50)) →
      (j ≤ pdepth θ 32 → d.relayWindow X hj.le H (A^o)) →
      d.RelayBudget X hj H (a.κ/12000) → d.RelayPrevious X j H →
      ∀ (t : UnitTorus) (i : Local.Lattice.Site (Tangent.Radii.order N A θ j)) (p : Ends),
      NearPair (t + Local.Lattice.center i) p (3/2*(M*Real.log N*Tangent.Radii.radius N A θ j)) →
      let S := d.room.self_of_nhds.safe (level s N θ j)
      Capped ((d.savedLaw hj t i).restrict (S ×ˢ S)) 128 (d.reportDelta hj.le hj.le X p)
        (N^(-1/6:ℝ)*H) ∧
        Capped ((d.savedLaw hj t i).restrict (S ×ˢ S)) 2 (d.reportDelta hj.le hj.le X p)
          (N^(-64:ℝ)*H) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_outage q B θ Ω)
  filter_upwards [relay_mature a hM hM' hθ c Ω,relay_merge,precision_gain,relay_discount b.pos o hsize,
    eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (1/β),eventually_ge_atTop b.C,
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (15*M),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((2+2*φ.radius+2*m.d.φ.radius)/M)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b.C/M))]
    with N late total gain discount hn₀ hn₁ hn hπ hβ hC hφ hm ha hB hm' hwidth hL A C J w s d
      hd hs hw h j hj X H hH hscale hact hwin htest hprev t u p hp S
  have hn' := d.fit.low
  have hA := hn.trans hn'
  have hr := h₀' A (hn₀.trans hn') s
  have hbad := h₁' A (hn₁.trans hn') d h hj hact (t + Local.Lattice.center u)
  have he := d.saved_prefix hj t u
  have hu := (div_le_iff₀' hM').mp hwidth
  have hu' := (div_le_iff₀' hM').mp hL
  have hgap : 15*(M*Real.log N) ≤ A^3 := by
    rw [←mul_assoc]
    have hx : Real.log N ≤ A := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn),hn']
    exact (mul_le_mul (hm'.trans hn') hx (Real.log_nonneg hn) s.pos.le).trans
      ((sq A).symm.trans_le (pow_le_pow_right₀ hA (by decide)))
  have hb' := (hB.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0))
  by_cases hj' : j ≤ pdepth θ 32
  · have hm₀ := (d.relay_face_price hr (hπ.trans hn') hj.le).2.1
    have hh := relay_low b ho hb hH hj (hwin hj') (hC.trans hn') hm₀
      hd hs h hw hu hgap hb' (hφ.trans hn') (hm.trans hn') (ha.trans hn')
      (t+Local.Lattice.center u) he p hp hu' hbad
    obtain ⟨hf,hg⟩ := discount hn' d.fit.high hH.le (d.site hj.le).positive
    have hh' : N^(-80:ℝ)*H ≤ 2*(N^(-1/5:ℝ)*H) := by
      have hxy := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
        (by norm_num : (-80:ℝ) ≤ -1/5)) hH.le
      linarith only [hxy,show 0 ≤ N^(-80:ℝ)*H by have := zero_lt_one.trans_le hn;positivity]
    have hg₁ := hh.mono ((add_le_add hf
      (mul_le_mul_of_nonneg_left (hg.trans hh') zero_le_two)).trans (total hH.le))
    have hz := d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound
    have hu₁ : 2*(ν₀).real (S \ S) ≤ Real.exp (-A/80) := by
      simp only [Set.diff_self, measureReal_empty, mul_zero]; positivity
    exact ⟨hg₁,(precision_on_quiet he.left he.right hz hz hu₁
      (hh.mono (add_le_add hf (mul_le_mul_of_nonneg_left hg zero_le_two))) hg₁).mono
        (gain hn' hH.le)⟩
  have hl := lt_of_not_ge hj'
  cases j with
  | zero => omega
  | succ k =>
    let i := k+1-(pdepth θ 32+1)
    have hcut := d.relay_face h hj.le (i:=i) rfl hl
    have hflags := hprev k rfl
    have htrack : d.RelayTrack i (k+1) X (d.savedLaw hj t u) (t+Local.Lattice.center u) H c := by
      refine ⟨hd,hs,⟨C,h⟩,⟨J,hw⟩,hscale,hr,?_,hu,hgap,hb',hφ.trans hn',
        hm.trans hn',ha.trans hn',he,hcut.2.2,hcut.2.1.trans ?_⟩
      · exact (hβ.trans hn').trans (by linarith only [Real.add_one_le_exp A])
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hu,φ.radius_nonneg,m.d.φ.radius_nonneg]) (d.fit.pos hj.le).le
    have hd₀ := late d hj hl hH htrack htest hflags.1 p hp
    have heq : d.relayCalm (k+1) (t+Local.Lattice.center u) =
        d.shelter i (k+1) (t+Local.Lattice.center u) := by
      unfold relayCalm nearFace
      rw [if_neg hj']
      rfl
    rw [heq] at hbad
    have hh := relay_failure (F:=fun z => Reading.report (d.site hj.le).positive
        (d.current hj.le hj.le X z) p) he.left he.right
      (d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound)
      (d.shelter_meas i hj.le (t+Local.Lattice.center u)) hbad hd₀
      (d.relay_paid (j:=k) hj.le hflags.2.1 p (hflags.2.2 hj.le p))
    have hplus := hh.mono (total hH.le)
    refine ⟨hplus,(precision_on_quiet he.left he.right
      (d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound)
      (d.shelter_meas i hj.le (t+Local.Lattice.center u)) hbad hd₀ hplus).mono ?_⟩
    exact le_trans (add_le_add (le_add_of_nonneg_right
      (show 0 ≤ 2*(N^(-80:ℝ)*H) by have := zero_lt_one.trans_le hn; positivity)) le_rfl)
      (gain hn' hH.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
