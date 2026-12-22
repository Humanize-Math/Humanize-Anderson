import PaperAlignment.CommonSegmentPhysical
import PaperAlignment.CommonSegmentReads
import PaperAlignment.CommonSegmentRates

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentProofFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem orbit_terminal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ {L J R T A K E Q d D₀ H : ℝ} {v : Gauge W φ m B L}
      {p z : State} {c : ℝ → ℝ} {k i : ℕ} {m₀ : Coordinates.Kinetic},
    SecantRates β B L N δ A K →
    OrbitRange v (-N/100) N J R δ ξ Q →
    v.ZeroMassTrack J R T p z c → v.ChordStrip J R E T →
    Trajectory.Body.Safe β J L p → Trajectory.Body.Safe β J L z →
    v.Observation (-N/100) → i < k → 0 < arcSize N p z k →
    ‖m₀‖ ≤ β/1024 → 1 ≤ H → 256/β ≤ d → Meter.shellConstant ≤ D₀ →
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let a := chordAnchor p z k i
    let U := secantDirection N p z k
    let Z := arcSize N p z k
    let S := v.stripTable (-N/100) p z c k i r
    v.OrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N (Z/N) J R Q U →
    ‖arcMatrix p z k i r - a‖ ≤ (L^4)⁻¹ →
    N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a ∈ Icc (1:ℝ) (256/β) →
    |N*Meter.velocity μ₀ (S.d S.n) (S.t S.n) a U (S.P S.n) (Z/N)| ≤ H →
    Nonempty (StripBands μ₀ S a m₀ Z N D₀ ξ) ∧
    Meter.Finish μ₀ (S.d S.n) (S.t S.n) a U (S.P S.n) Z N d (N^(-(2*δ))) H := by
  filter_upwards [orbit_range_physical W φ m B hξ hd hx] with N hclose
  intro L J R T A K E Q d D₀ H v p z c k i m₀ w o h g hp hz ho hi hw hm hH hD hshell
  let y := -N/100
  let j := v.grid.firstFace y
  let f := secantPath p z c k i
  have hn := w.mesh.fine.positive
  have he := Chord.safe_ends hp hz v.pos
  have hs : 1/Real.sqrt L ≤ β/1024 := w.small.trans (by linarith only [q.beta])
  have ha₀ := (chord_node he hi).trans g.region.range.small
  have ha := ha₀.trans w.small
  have hkin : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (f t)‖ ≤ β/1024 :=
    fun t ht => (he.matrix_close (segment_mem hi ht)).trans (g.region.range.small.trans hs)
  have hinside : ∀ t ∈ Icc (0:ℝ) 1, Inside L (f t) :=
    fun t ht => (h.2 _ (segment_mem hi ht)).2.1.toInside
  obtain ⟨hl,ht,h₁⟩ := ho.range (v.grid.firstFace (-N/100)+1)
  simp only [stopIndex,min_eq_right (Nat.le_succ _),stopTime,if_neg (Nat.not_succ_le_self _)] at hl ht h₁
  obtain ⟨M,I,C,hreg,hgrid⟩ := h.secant_regular g hp hz hs hi hl ht h₁
    (ha₀.trans hs)
  filter_upwards [terminal_reader hgrid ho hinside hkin] with r hread hr a U Z S e hnear hpri hvel
  obtain ⟨hder,⟨hq⟩,hmark⟩ := hread hr
  have hs' := h.terminal_grid g hp hz hs hi ho hm hr
  have hh := hs'.2.2
  obtain ⟨h₁,h₂⟩ := secant_move hn hw
  have hb : β ≤ 1 := by linarith only [q.short]
  have hband := (first_range hn e.lower e.upper (e.regular.domain _ (Ioo_subset_Icc_self hr))).2
  have hclock := exact_secant_clock (c:=c) he g.region.range hb hi hr hn hw e.regular.smooth
    hband e.small
  have hc : N*(Z/N) = Z := mul_div_cancel₀ Z hn.ne'
  have hclock' := congrArg (fun x : ℝ => Meter.scalarClock N (kinetic (f r)) U ((f r).2.1^2)
    (2*(f r).2.1*secantSlope p z k i r/(Z/N)) * x) hc
  have hwclock := hclock'.trans hclock
  have hderiv : HasDerivAt (fun t => kinetic (f t)) ((Z/N) • U) r :=
    arcMatrix_derivative hn hw i r
  have hshot : v.Shot (-N/100) := v.strip_shot (by linarith only [e.start,v.pos])
    (by linarith only [e.stop,mul_pos q.beta v.pos])
  obtain ⟨hbase,hmove⟩ := terminal_table_profile hreg hr U (Z/N)
  have hbase' : N*Meter.primary law₀ (v.gridPhase j (f r)) (radiusTime y) a ∈ Icc (1:ℝ) (256/β) := by
    simp only [Function.comp_apply] at hbase
    rw [hbase]
    exact hpri
  have hmove' : |N*Meter.velocity law₀ (v.gridPhase j (f r)) (radiusTime y) a U
      (Meter.pulse (v.gridPhase j ∘ f) (radiusTime y) a r) (Z/N)| ≤ H := by
    simp only [Function.comp_apply] at hmove
    rw [hmove]
    exact hvel
  have hwidth := (add_le_add ha₀ (le_refl (N^(-(2*δ))))).trans w.width
  have hcore := hclose (H:=H) (Q:=Meter.pulse (v.gridPhase j ∘ f) (radiusTime y) a r) (u₀:=secantMove N p z k) (a:=a) (m₀:=m₀) (D₀:=d)
    e o hshot hr h₁ h₂ hwclock hkin ha hm hderiv hder hq hmark w.lower w.phase hnear hw hH hD
    hwidth hh hbase' hmove'
  exact ⟨strip_terminal_bands hn hw hshell hreg hr hs'.2.1 hcore.1,
    strip_terminal_finish hreg hr hcore.2⟩

#print axioms orbit_terminal
end Gauge
end Critical.Shield.Method.Vary
