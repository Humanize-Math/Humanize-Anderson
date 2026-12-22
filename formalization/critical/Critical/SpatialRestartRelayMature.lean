import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayTrack
import Critical.SpatialRestartRelayBudget
import Critical.SpatialRestartRelayGuard
import Critical.SpatialRestartRelayRadii
import Critical.SpatialRestartGreenLive
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayMatureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayMatureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayMatureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


local notation "rr" => (M*Real.log N*rad (k+1))

theorem relay_rows (h : Regime C N θ) (hk : k < endIndex) (X : TangentV) (hn : 1 ≤ N) (hH : 0 ≤ H)
    (hg : d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ)
    (Q : Set Z₀) (hQ : Q ⊆ (h₀).safe (indices (k+1))) :
    HeatRows ((ν₀).restrict Q) (d.current (j:=k) (k:=k+1) hk.le hk X)
      (d.site hk.le).positive (N*H) := by
  have hn' := zero_lt_one.trans_le hn
  have hs : Q ⊆ (h₀).safe (indices k) := by
    intro z hz
    exact Shot.later_safe (h₀) (d.level_le hk (Nat.le_succ k) h) (hQ hz)
  refine ⟨(d.live_measurable hk.le hk X).mono_measure (Measure.restrict_mono hs le_rfl),
    mul_nonneg hn'.le hH,?_⟩
  intro p
  refine ((((hg hk).1 p).capped.mono_measure (Measure.restrict_mono hQ le_rfl))).mono ?_
  rw [←mul_assoc, ←Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hn (by norm_num)) hH

theorem relay_mature (a : PulseLensCharges q) (hM : relayWidth a ≤ M)
    (hM' : 0 < M) (hθ : 0 < θ) (c : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ N in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M)
      {k : ℕ} (hj : k+1 < Tangent.Radii.count N A θ),
      pdepth θ 32 < k+1 →
    ∀ {X : TangentV} {H : ℝ} {x : UnitTorus} {μ : Measure ((ℕ→Ω)×(ℕ→Ω))} [IsProbabilityMeasure μ],
      0 < H →
      let i := k+1-(pdepth θ 32+1)
      d.RelayTrack i (k+1) X μ x H c → d.RelayBudget X hj H (a.κ/12000) →
      d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ →
      let R := M*Real.log N*Tangent.Radii.radius N A θ (k+1)
      let Q := d.shelter i (k+1) x
      ∀ p : Ends, NearPair x p (3/2*R) →
        Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hj.le hj.le X p) (N^(-80:ℝ)*H) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (relay_guard q Ω a c 1)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_reduce a c)
  have hκ : 0 < a.κ/12000 := by have := a.hκ; positivity
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (200*Real.pi), relay_room a hM',relay_wide a hM,
    Shot.Thermal.gain_power hθ hκ (biasSteps θ*5) (4*(feeRate a.hκ*a.L^2))]
    with N hn₀ hn₁ hn hπ hv hw hg P W φ B m A s w d k hj hj' X H x μ _ hH i u ht hu R Q p hp
  obtain ⟨C,h⟩ := u.regime
  have hik : i ≤ k := by unfold i;omega
  have hk : k < Tangent.Radii.count N A θ := hj.le
  have hi := hik.trans hk.le
  have hn' := d.fit.low
  have hA := hn.trans hn'
  have ha := s.pos
  have hr := d.fit.pos hk.le
  have hr' := d.fit.pos hj.le
  obtain ⟨hsep,hquot,hupper,hgain,hr₁,hr₂,hr₃⟩ := hv hn hn' h hr hr'
    (d.fit.ratio hk).1 (h.bounds d.fit hk).2.2
  have hsize : 2 ≤ M*Real.log N := by
    linarith only [u.width,φ.radius_nonneg,m.d.φ.radius_nonneg]
  have hR : Tangent.Radii.radius N A θ (k+1) ≤ R :=
    le_mul_of_one_le_left hr'.le (by linarith only [hsize])
  have hR' := hr'.trans_le hR
  have hq := d.relay_face h hj.le (i:=i) rfl hj'
  have hij : A^16*Tangent.Radii.radius N A θ i ≤ Tangent.Radii.radius N A θ k := by
    refine le_of_mul_le_mul_left ?_ ha
    rw [← mul_assoc, ←pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 17 ≤ 32))
      (d.fit.pos hi).le).trans (hq.1.le.trans hupper)
  let Y := Real.exp (a.κ/12000*N^(θ/2))*H
  have hY : H ≤ Y := le_mul_of_one_le_left hH.le
    (Real.one_le_exp_iff.mpr (by have := a.hκ;have := d.fit.positive;positivity))
  have hm' := hH.le.trans hY
  have hrow : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict
      (d.room.self_of_nhds.safe (level s N θ i))) (d.current hi hj.le X)
      (d.site hi).positive Y :=
    ⟨d.live_measurable hi hj.le X,hm',ht⟩
  have hl := h₀' A (hn₀.trans hn') d u.switches u.dependency hi hj.le u.scale hH hY hrow
    hij (show Tangent.Radii.radius N A θ k ≤ R by linarith only [hR,hsep,hr])
    (by simpa only [one_mul] using hr₁)
  have hsub : Q ⊆ d.room.self_of_nhds.safe (level s N θ (k+1)) := fun _ hz => hz.1
  have hsub' := Measure.restrict_mono
    (show Q ⊆ d.room.self_of_nhds.safe (level s N θ i) from
      fun _ hz => Shot.later_safe _ u.before.le (hsub hz))
    (le_refl (Seed.product P : Measure (ℕ → Ω)))
  have hrow₀ : HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict Q)
      (d.current hi hj.le X) (d.site hi).positive Y :=
    ⟨hrow.measured.mono_measure hsub',hm',fun y => (hrow.prices y).mono_measure hsub'⟩
  have hrow₁ := d.relay_rows h hk X hn hH.le hu Q hsub
  have hs₀ := (d.relay_face_price u.switches (hπ.trans hn') hi).1
  obtain ⟨hs₁,hl₁,hu₁⟩ := d.relay_face_price u.switches (hπ.trans hn') hk.le
  obtain ⟨_,hl₂,hu₂⟩ := d.relay_face_price u.switches (hπ.trans hn') hj.le
  have hratio : (Tangent.Radii.radius N A θ k)^2/(d.site hi).S ≤ A^(biasSteps θ) := by
    rw [div_le_iff₀ (d.site hi).positive,d.site_time]
    refine (d.fit.site_ratio h hik hk.le).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA ?_) (sq_nonneg _))
    unfold biasSteps i
    omega
  have hfee := hg ha d.fit.high hgain
  rw [pow_mul] at hfee
  have hfee' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := (d.site hi).positive; positivity) hratio 5)
    (show (0:ℝ) ≤ 4*(feeRate a.hκ*a.L^2) by
      have := feeRate_nn a.hκ
      positivity)).trans hfee
  have hb₁ : 4*(d.site hi).S ≤ (d.site hk.le).S := by
    rw [d.site_time,d.site_time]
    have hx : 2*Tangent.Radii.radius N A θ i ≤ Tangent.Radii.radius N A θ k :=
      (mul_le_mul_of_nonneg_right ((by linarith only [s.large] : 2 ≤ A).trans
        (le_self_pow₀ hA (by decide : (16:ℕ) ≠ 0))) (d.fit.pos hi).le).trans hij
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two (d.fit.pos hi).le) hx 2]
  have hm := h₁' A (hn₁.trans hn') hH.le (d.site hi).positive hr
    (by rw [← d.site_time hk.le];linarith only [hb₁,(d.site hi).positive])
    hu₁ hs₀ hm' hr₂ hfee'
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hgain hκ.le)) hH.le)
  have hd : 4*(d.site hk.le).S ≤ (d.site hj.le).S := by
    rw [d.site_time,d.site_time]
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two hr.le) hsep 2]
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw hH.le (d.site hk.le).positive hr'
    (by rwa [d.site_time]) d.fit.high (le_refl (N*H))
  have he := h₁' A (hn₁.trans hn') hH.le (d.site hk.le).positive hr'
    (by rw [← d.site_time hj.le];linarith only [hd,(d.site hk.le).positive])
    hu₂ hs₁ (mul_nonneg (zero_le_one.trans hn) hH.le) hr₃ hw₁ hw₂
  have hReq : R = M*Real.log N*Tangent.Radii.radius N A θ (k+1) := rfl
  refine Capped.mono (u.step hik (Nat.le_succ k) le_rfl hj p ?_ a hl₂ hj.le hk.le hd hrow₁ ?_)
    (he.trans (mul_le_mul_of_nonneg_right hw₃ hH.le))
  · exact ⟨hp.1.trans (by linarith only [hR',hReq]),hp.2.trans (by linarith only [hR',hReq])⟩
  intro v hv'
  have hp' := hp.extend hv'
  have hh : NearPair x v (2*R) :=
    ⟨hp'.1.trans (by linarith only [hR',hReq]),hp'.2.trans (by linarith only [hR',hReq])⟩
  refine Capped.mono (u.step le_rfl hik (Nat.le_succ k) hj v hh a hl₁ hk.le hi hb₁ hrow₀ ?_)
    (hm.trans ?_)
  · intro y hy
    exact u.beginning hi hj hH hl y ((hp'.extend hy).2.trans (by linarith only [hR',hReq]))
  have hlo : 2*(R/Tangent.Radii.radius N A θ (k+1)) ≤ R/Tangent.Radii.radius N A θ k := by
    rw [←mul_div_assoc,div_le_div_iff₀ hr' hr]
    linarith only [mul_le_mul_of_nonneg_left hsep hR'.le]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left hH.le hn)
    hH.le (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hlo a.hκ.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
