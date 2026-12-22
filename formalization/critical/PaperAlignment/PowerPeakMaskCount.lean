import PaperAlignment.PowerPeakJointMask
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open Classical Metric


variable {H : ℕ} {C Q : ℝ}

def ActiveRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (a : Course (Space Ω) m) (b : ℝ) (δ : Kinetic) {n : ℝ} (hn : 0 < n)
    (H : ℕ) (d K C c Q : ℝ) :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Q ∧
    ∀ z ∉ E, Tally a.r (m.readMask W φ a.i a.r B b δ a.a hn) H d K C c z

theorem pulse_transfer (h : s.Room (-A,x,0)) (hr : let p := record s.pos x
    ActiveRange W φ m B (s.sample x) p.c p.kinetic (s.start x).good.2.1.1 H d K C (β/2) Q) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Q ∧
      ∀ z ∉ E, Tally s.grid h.alarmCell H d K C (β/2) z := by
  have hh (M : ℝ) (hM : 0 < M) (he : M = A) :
      (record hM x).c = (record s.pos x).c ∧
      (record hM x).kinetic = (record s.pos x).kinetic := by
    subst M
    exact ⟨rfl,rfl⟩
  have hu : h.data.c = (record s.pos x).c ∧ h.data.kinetic = (record s.pos x).kinetic :=
    hh _ h.pos (neg_neg _)
  have he {n : ℝ} (hn : 0 < n) (he : n = (⌊(record s.pos x).i.length⌋₊:ℝ)) :
      ActiveRange W φ m B (s.sample x) h.data.c h.data.kinetic hn H d K C (β/2) Q := by
    subst n
    rw [hu.1,hu.2]
    exact hr
  have ht := he s.rolling_good.2.1.1 (by rw [record_length])
  rw [← h.pulse_sample] at ht
  exact ht

end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open Classical Metric


variable {H : ℕ} {C Q : ℝ}


theorem all_mask_grid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) (hQ : 0 ≤ Q) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∃ (H : ℕ) (K C : ℝ), 0 < H ∧ 0 < K ∧ 0 < C ∧ ∀ d : ℝ,
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-Q*A) ∧
        ∀ z ∉ E, Tally s.grid h.alarmCell H d K C (β/2) z := by
  filter_upwards [paper_clusters W φ 2 (by norm_num) hu hQ,eventually_gt_atTop (0:ℝ)]
    with B hp hb q m f hh hδ
  obtain ⟨l,hl⟩ := (all_inward W φ m 2 (by norm_num) f hh hb hδ hu
    FixedMass.talenti_sharp_sobolev_four).exists
  filter_upwards [hl] with R hr
  filter_upwards [hr] with J hJ
  let L := (rateAt l).height φ β J
  obtain ⟨H,K,C,hH,hK,hC,ho⟩ := hp q m f hh hδ L J
  refine ⟨H,K,C,hH,hK,hC,?_⟩
  intro d
  filter_upwards [ho d,hJ] with A ha hi s x h hx hf
  let a := s.sample x
  have hv := s.valid hx
  have hu := hi _ (s.at_length x) hv
  have hh : Face a (-β*A) a.r.k := by
    refine ⟨le_rfl,?_⟩
    have hs : a.r.logPoint a.r.k = -β*A := final_radius a
    rw [← hs]
    exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
  have ht := (hf.near (by linarith only [hu.large]) hu.gap hh).1
  let p := record s.pos x
  let hG := matrixCube_of_upper p.symm p.cube
  have hn := (s.start x).good.2.1.1
  have he := ha (i:=p.i) (c:=p.c) (x:=p.i.y*Real.sqrt p.G.det/p.i.length-1)
    hG hn (s.mesh x) hv ht
  exact pulse_transfer h (mask_transfer m W φ p.i (s.mesh x) B p.c p.kinetic
    (matrixHeat p.G hG) hn he)
end Critical.Shield.Method.Vary.Gauge.Room
end
