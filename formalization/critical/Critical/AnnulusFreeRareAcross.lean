import Critical.AnnulusFreeRareApart
import Critical.AnnulusFreeRareBelt
import Critical.SpatialRestartRelayPass
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rareAcrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1060000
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

local instance rareAcrossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rareAcrossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


def OffAxis (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ p : Ends, M*Real.log N*rad j < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*rad j →
    let S := (h₀).safe (indices j)
    let F := fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p
    Capped ((ν₀).restrict S) 128 F (2*(N^(-15:ℝ)*H)) ∧ Capped ((ν₀).restrict S) 2 F (N^(-80:ℝ)*H)

theorem OffAxis.middle {d : Board s w N θ M} {hj : j < endIndex}
    (h : d.OffAxis hj X H) : d.MiddleReports hj X H :=
  fun p hp hu => (h p hp hu).2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem latest_relay (h : Regime C N θ) (hj : k+1 < endIndex)
    (hj' : pdepth θ 32 < k+1) :
    ∃ i < k, k+1-(pdepth θ 32+1) ≤ i ∧ A^16*rad i ≤ rad k ∧ rad k ≤ A^17*rad i ∧
      indices i < indices (k+1) ∧ A^8*Real.sqrt (s.grid.t (indices i+1)) ≤ 2*rad (k+1) := by
  let i₀ := k+1-(pdepth θ 32+1)
  have hk : k < endIndex := hj.le
  have ha : 2 ≤ A := by linarith only [s.large]
  have hA := one_le_two.trans ha
  have hp := s.pos
  have hb (v : ℕ) (hv : v < endIndex) : rad (v+1) ≤ A*rad v := by
    have hc := (h.bounds d.fit hv).2.2
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans d.fit.positive).le] at hc
    exact (div_le_iff₀ (d.fit.pos hv.le)).mp (hc.trans
      ((Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
        (by norm_num; linarith only [h.short])).trans ((Real.rpow_one N).le.trans d.fit.low)))
  let I := (Finset.Icc i₀ k).filter (fun n => A^16*rad n ≤ rad k)
  have he : I.Nonempty := by
    have hq := d.relay_face h hj.le (i:=i₀) rfl hj'
    have h₀' : i₀ ≤ k := by unfold i₀;omega
    refine ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h₀'⟩,?_⟩⟩
    refine le_of_mul_le_mul_left ?_ hp
    rw [←mul_assoc, ←pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 17 ≤ 32))
      (d.fit.pos (h₀'.trans hk.le)).le).trans (hq.1.le.trans (hb _ hk))
  let p := I.max' he
  obtain ⟨hm,hz⟩ := Finset.mem_filter.mp (I.max'_mem he)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
  change i₀ ≤ p at h₁
  change p ≤ k at h₂
  change A^16*rad p ≤ rad k at hz
  have hi := h₂.trans hk.le
  have hr := d.fit.pos hi
  have hsep : A^8*rad p ≤ rad k := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA (by decide : 8 ≤ 16)) hr.le).trans hz
  have hlt : 2*rad p ≤ rad k := (mul_le_mul_of_nonneg_right
    (ha.trans (le_self_pow₀ hA (by decide : (8:ℕ) ≠ 0))) hr.le).trans hsep
  have hpk : p < k := lt_of_le_of_ne h₂ fun h' => by
    rw [h'] at hlt
    linarith only [hlt,d.fit.pos hk.le]
  have ht := d.fit.site_le h (Nat.le_succ k) hj.le
  have hw : Real.sqrt (s.grid.t (indices p+1)) ≤ 2*rad p := (d.scheduled_radius h hi).2.2
  change rad k ≤ rad (k+1) at ht
  refine ⟨p,hpk,h₁,hz,?_,?_,?_⟩
  · have hnx : rad k ≤ A^16*rad (p+1) := by
      by_contra! hcon
      have hh : p+1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨h₁.trans (Nat.le_succ p),hpk⟩,hcon.le⟩
      exact Nat.not_succ_le_self p (Finset.le_max' I _ hh)
    exact hnx.trans ((mul_le_mul_of_nonneg_left (hb _ (hpk.trans hk)) (by positivity)).trans_eq
      (by ring))
  · refine lt_of_le_of_ne (d.level_le hj.le (h₂.trans (Nat.le_succ _)) h) ?_
    intro heq
    change indices p = indices (k+1) at heq
    have hv := (d.scheduled_radius h hj.le).2.1
    change rad (k+1) ≤ Real.sqrt (s.grid.t (indices (k+1)+1)) at hv
    rw [←heq] at hv
    have hl := (le_div_iff₀ (d.fit.pos hk.le)).mp (d.fit.ratio hk).1
    have hu := mul_le_mul_of_nonneg_right (show 2 ≤ N^θ/2 by linarith only [h.low])
      (d.fit.pos hk.le).le
    linarith only [hu,hl,hv,hw,hlt,hr]
  · linarith only [mul_le_mul_of_nonneg_left hw (pow_nonneg hp.le 8),hsep,ht]

theorem off_axis (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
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
      d.BackBudget X hj H (a.κ/12000) → (∀ k, k+1 = j → d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ) →
      d.RemoteAlarm hj X H → d.OffAxis hj X H := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (switch_ready W φ m B)
  obtain ⟨A₁,h₁'⟩ := eventually_atTop.1 (relay_outage q B θ Ω)
  filter_upwards [relay_outside a hM hM' hθ c Ω,
    relay_decay (by norm_num : (0:ℝ) < 1/100) 1 zero_le_one,
    relay_decay (by norm_num : (0:ℝ) < 63/(128*80)) 0 zero_le_two,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (20000000/M)),relay_discount b.pos o hsize,
    eventually_ge_atTop A₀,eventually_ge_atTop A₁,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (200*Real.pi),eventually_ge_atTop (1/β),eventually_ge_atTop b.C,
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (15*M),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((2+2*φ.radius+2*m.d.φ.radius)/M)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b.C/M))]
    with N late damp speed far discount hn₀ hn₁ hN hπ hβ hC hφ hm ha hB hm' hwidth hL A C J w s d
      hd hs hw h j hj X H hH hscale hact hwin htest hprev hact' p hp hup S F
  have hn := one_le_two.trans hN
  have hn' := d.fit.low
  have hA := hn.trans hn'
  have hr := h₀' A (hn₀.trans hn') s
  have hbad := h₁' A (hn₁.trans hn') d h hj hact p.1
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
    have hr : A^2*Tangent.Radii.radius N A θ j ≤ 1 := by
      have hh := (damp hn' d.fit.high zero_le_one le_rfl).2
      have he := Real.exp_le_exp.mpr (d.radius_upper hj.le)
      rw [Real.exp_log (d.fit.pos hj.le),show -A/100 = -(1/100*A) by ring] at he
      simp only [one_mul,mul_one] at hh
      exact (mul_le_mul (pow_le_pow_right₀ hA (by decide : 2 ≤ 5*1)) he
        (d.fit.pos hj.le).le (by positivity)).trans (hh.trans
          (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)))
    have hh := relay_dawn b ho hH hj (hwin hj') (hC.trans hn') hm₀ hs h p hp hu'
      ((div_le_iff₀' hM').mp far) (hp.le.trans (hup.trans hr))
    have fc := (discount hn' d.fit.high hH.le (d.site hj.le).positive).1
    have hc := hh.mono (show _ ≤ N^(-80:ℝ)*H by
      exact (le_mul_of_one_le_left hh.pos one_le_two).trans fc)
    refine ⟨hc.mono ?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
        (by norm_num : (-80:ℝ) ≤ -15)) hH.le).trans (le_mul_of_one_le_left
          (by have := zero_lt_one.trans_le hn;positivity) one_le_two)
    have hS := d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound
    obtain ⟨Z,hZ,hz⟩ := hc
    refine ⟨S.indicator Z,((hZ.indicator hS).limit (by decide)).mono_measure
      Measure.restrict_le_self,?_⟩
    filter_upwards [hz,ae_restrict_mem hS] with z hz' hz''
    rwa [Set.indicator_of_mem hz'']
  have hl := lt_of_not_ge hj'
  cases j with
  | zero => omega
  | succ k =>
    obtain ⟨i,hik,hilo,hix,hxi,hbefore,hroom⟩ := d.latest_relay h hj hl
    have hflags := hprev k rfl
    letI := d.slice_pos hj
    let u : Local.Lattice.Site (Tangent.Radii.order N A θ (k+1)) := 0
    let t := p.1 - Local.Lattice.center u
    have he := d.saved_prefix hj t u
    rw [show t + Local.Lattice.center u = p.1 by unfold t; rw [sub_add_cancel]] at he
    have htrack : d.RelayTrack i (k+1) X (d.savedLaw hj t u) p.1 H c := by
      refine ⟨hd,hs,⟨C,h⟩,⟨J,hw⟩,hscale,hr,?_,hu,hgap,hb',hφ.trans hn',
        hm.trans hn',ha.trans hn',he,hbefore,hroom.trans ?_⟩
      · exact (hβ.trans hn').trans (by linarith only [Real.add_one_le_exp A])
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hu,φ.radius_nonneg,m.d.φ.radius_nonneg]) (d.fit.pos hj.le).le
    have hd₀ := late d hj hl hH i hilo hik.le hix htrack htest hflags p rfl hp hup
    have hsub : d.relayCalm (k+1) p.1 ⊆ d.shelter i (k+1) p.1 := by
      unfold relayCalm nearFace
      rw [if_neg hj']
      intro z hz
      have hh := (hik.le.trans (Nat.le_succ k)).trans hj.le
      exact ⟨hz.1,d.shelter_rest (i:=k+1-(pdepth θ 32+1)) (j:=k+1) (k:=k+1)
        hz (d.level_le hh hilo h) le_rfl (by rw [dist_self,add_zero])⟩
    have hbad' := (mul_le_mul_of_nonneg_left (measureReal_mono
      (show S \ d.shelter i (k+1) p.1 ⊆ S \ d.relayCalm (k+1) p.1 from
        fun z hz => ⟨hz.1,fun hs => hz.2 (hsub hs)⟩))
      zero_le_two).trans hbad
    have hfast := (speed hn' d.fit.high hH.le le_rfl).2
    simp only [mul_zero,pow_zero,mul_one] at hfast
    exact active_price (d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small hj.le).bound)
      (d.shelter_meas i hj.le p.1) hN hH.le hbad' hfast
      hd₀ (hact' hl i hik hilo hxi p hp hup)

end Board
end Gauge
end Critical.Shield.Method.Vary
