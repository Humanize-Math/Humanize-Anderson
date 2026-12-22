import Critical.SpatialRestartEnsemble
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartPreciseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartPreciseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartPreciseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartPreciseVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem difference_mono {hk : k ≤ endIndex} {S : Finset ℕ}
    {a b e a' b' e' : ℝ} (h : d.WindowDifference hk X x S E ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : d.WindowDifference hk X x S E ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

private theorem slot_card : (backWindows θ n r k).card ≤ (lag)+1 := by
  unfold backWindows
  rw [Nat.card_Icc]
  omega

end Clearing

def restartPower (θ : ℝ) (n r f : ℕ) :=
  Clearing.monitorPower f n + 1 + ((4*slotLag θ n r+2)*5+123+(slotLag θ n r+depth θ))

namespace Clearing
theorem precise (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (f n r : ℕ)
    (hη : historyExponent m+87 ≤ η) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {C C₀ : ℝ} {j k l L : ℕ} (hj : j < Tangent.Radii.count N A θ)
      (_hl : l ∈ between s N θ j) (hkj : k ≤ j),
      Regime C₀ N θ → slotLag θ n r ≤ k → 4*slotLag θ n r ≤ f →
      d.SensorLine → d.DecisionSignals → ∀ {ε D κ : ℝ}, 0 ≤ ε →
      FrozenWindow s f n 1 K η C ε D κ L →
      ∀ {E : Set (ℕ → Ω)}, (∀ z ∉ E, Cloud.CompactPast s.grid (fun r =>
        d.room.self_of_nhds.frozenMask r z) (level s N θ k) n f A) →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H → d.SlotReady X →
        (∀ i ∈ backWindows θ n r k, d.physicalReadings.D i X ≤ A^(slotLag θ n r+depth θ)*H) →
        ∀ x : UnitTorus,
          d.WindowDifference (hkj.trans hj.le) X x (backWindows θ n r k) E (sensorRadius s l)
            (A^(restartPower θ n r f)*H/scaling w A (Tangent.Radii.radius N A θ 0) X)
            (Real.exp ((historyExponent m+43)*A)) (Real.exp (-37*A)) := by
  obtain ⟨D,γ,hD,hγ,hw⟩ := Room.warm_half_legs q
  let Q := Multiply q m D
  have hQ : 0 ≤ Q := by
    have h₁ := q.setup.nonneg
    have h₂ := responseGain_nonneg m
    have h₃ := q.setup.loss.pos
    unfold Q Multiply
    positivity
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds zero_lt_one)
  have hc := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1:ℕ)) (1:ℝ)
    zero_lt_one).const_mul q.setup.loss.K
  rw [mul_zero] at hc
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((charges (D:=D) f n hQ hγ hη).and hr).and
      ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))).and
       (hc.eventually (ge_mem_nhds zero_lt_one))))
  filter_upwards [proportional W φ m B (4*slotLag θ n r),
    eventually_ge_atTop (1024:ℝ),eventually_ge_atTop ((slotLag θ n r:ℝ)+1),
    eventually_ge_atTop (M+1),eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
      with N hc hN hn hm ht hlog A s w d C C₀ j k l L hj hl hkj g hlag hf hd hs
        ε D' κ he hp E hE X H hH hready hload x
  let p := slotLag θ n r
  let S := backWindows θ n r k
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have ha := s.pos
  have ha' := hN.trans d.fit.low
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcard : (S.card:ℝ) ≤ A :=
    (Nat.cast_le.mpr (slot_card (θ:=θ) (n:=n) (r:=r) (k:=k))).trans
      (by rw [Nat.cast_add,Nat.cast_one]; exact hn.trans d.fit.low)
  obtain ⟨⟨hfee,hsize⟩,hβ,hg⟩ := hT A (ht.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at hsize
  change q.setup.loss.K*(A^((1:ℕ):ℝ)*Real.exp (-1*A)) ≤ 1 at hg
  rw [Real.rpow_natCast,pow_one,neg_one_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hg
  have hlo : pdepth θ 32+1 ≤ k :=
    (Nat.le_add_right (pdepth θ 32+1) _).trans hlag
  have hkt := hkj.trans hj.le
  let a := A^((4*p+2)*5+123+(p+depth θ))*H/σ
  obtain ⟨hw₀,_,hM⟩ := d.restart_cube hkt (by linarith only [ha']) (hm.trans d.fit.low) hsize
  have hi (i) (hi : i ∈ S) : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
  have ho (i) (hli : i ∈ S) : Watched d hkt (hi i hli) X x E (sensorRadius s l)
      (bill f n Q A*a) (bill f n Q A*Real.exp ((historyExponent m+42)*A))
      (bill f n Q A*Real.exp (-38*A)+recess f n Q D γ η A*Real.exp ((historyExponent m+45)*A)) := by
    obtain ⟨hlow,hhigh⟩ := Finset.mem_Icc.mp hli
    change k - p ≤ i at hlow
    have hgap : i+(pdepth θ 32+1) ≤ k := by omega
    obtain ⟨b⟩ := d.clearing g (hk:=hkt) (i:=i) (by omega)
    obtain ⟨_,hr⟩ := d.slot_compare g hkt (hi i hli) (by omega) (r:=p) (by omega)
    obtain ⟨hpos,_⟩ := d.slot_spacing g hj hl hkj (by linarith only [hN]) hgap
    obtain ⟨hρ,hρ'⟩ := d.slot_sensor_size hj hl
    obtain ⟨hu,hv⟩ := hready.2 i ((hi i hli).trans hkt)
    have hratio := (div_le_iff₀ (d.site ((hi i hli).trans hkt)).positive).mp hr
    rw [d.site_time] at hratio
    let site := s.scheduled d.fit d.small hkt
    refine b.charge hd hs X g (by linarith only [ha']) hM
      (hratio.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A) hf) (d.site _).positive.le))
      he zero_le_one hp hE hD hγ
      (hw d.room.self_of_nhds site.bound site.arc hw₀)
      (hw d.room.self_of_nhds b.open_cut.le (s.grid.arc_right b.cut) (b.slender hw₀))
      hready.1 hβ hlog (s.grid.count.trans hg) ?_
    refine (hc d b X hready.1 hr (hv _ hpos) hρ hρ' hu
      (wide_spacing d g hj hl hkj ha') x).mono ?_ le_rfl le_rfl
    unfold a
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hload i hli) hσ.le)
      (by positivity)) ?_
    rw [pow_add A ((4*p+2)*5+123) (p+depth θ)]
    unfold p σ
    exact le_of_eq (by ring)
  obtain ⟨_,h₁,h₂,h₃⟩ := hfee (Nat.cast_nonneg _) hcard
  refine difference_mono (combined hi ho) ?_ h₂ h₃
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (by unfold a; positivity)).trans_eq ?_
  unfold a p σ restartPower
  rw [pow_add A (monitorPower f n+1)]
  ring
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
