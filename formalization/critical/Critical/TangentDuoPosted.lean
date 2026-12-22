import Critical.TangentDuoSuffixSeal
import Critical.AnnulusPointRoute

noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance duoDriftCarryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}

local notation "Op" => UnitTorusOperator
variable {T : Op}

open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2

/-- Only the deterministic zero and kinetic modes interact with the price
of changing the diagonal projection between the two times. -/
theorem posted_change (h : a.a = b.a) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (ht : a.S ≤ 1) {U : Op} {g : I → ℝ}
    (hf : f = released G b.S T) (hg : g = released G a.S U)
    {A B D W : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hr : a.S ≤ D*b.S)
    (hb : |b.S*f 0| ≤ A) (hu : |a.S*g 0| ≤ A)
    (hp : ‖project f‖ ≤ B) (hp' : ‖project g‖ ≤ B)
    (hv : Fourth.Thermal.Estimate a.S (g-f) (a.S*W))
    (x : UnitTorus × UnitTorus) :
    ‖report a.positive (projected U - carry a b (projected T)) x‖ ≤
      charge * (2*(D*A) + 2*B + W) := by
  have hi := zero_le_one.trans hD
  have h₁ : |a.S*f 0| ≤ D*A := by
    rw [abs_mul,abs_of_pos a.positive]
    refine (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ?_
    rw [abs_mul,abs_of_pos b.positive] at hb
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hi
  have h₂ : |a.S*(g 0-f 0)| ≤ 2*(D*A) := by
    rw [mul_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hu.trans (le_mul_of_one_le_left hA hD)) h₁)
  have h₃ : ‖project (g-f)‖ ≤ 2*B := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp' hp)
  have h₄ : Fourth.Thermal.limit a.S a.S (g-f) ≤ W := by
    rw [Fourth.Thermal.limit,div_le_iff₀ a.positive]
    exact hv.upper.trans_eq (mul_comm _ _)
  exact (change_thermal a b h hG ha ht hf hg hv x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₃) h₄) charge_nn)

open scoped ENNReal

theorem posted_residue {μ : Measure Y} [IsProbabilityMeasure μ] {S : Set Y}
    {X : Y → ℂ} {m n : ℂ} {W : ℝ} (hW : 0 ≤ W)
    (hX : AEStronglyMeasurable (fun z => X z-m) (μ.restrict S))
    (hF : eLpNorm (fun z => X z-n) 128 (μ.restrict S) ≤ ENNReal.ofReal (W/8))
    (he : ‖m-n‖ ≤ W/8) :
    eLpNorm (fun z => X z-m) 128 (μ.restrict S) ≤ ENNReal.ofReal (W/4) := by
  have hm : eLpNorm (fun _ => m-n) 128 (μ.restrict S) ≤ ENNReal.ofReal (W/8) := by
    refine (eLpNorm_mono_measure _ (show μ.restrict S ≤ μ from Measure.restrict_le_self)).trans ?_
    let V := fun _ : Y => m-n
    have hb : ∀ᵐ z ∂μ, ‖V z‖ ≤ W/8 := .of_forall fun _ => he
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  have hv : AEStronglyMeasurable (fun z => X z-n) (μ.restrict S) := by
    have hu : AEStronglyMeasurable (fun z => X z) (μ.restrict S) := by
      have hk : AEStronglyMeasurable (fun _ => m) (μ.restrict S) := aestronglyMeasurable_const
      convert hX.add hk using 1
      funext z;rw [Pi.add_apply,sub_add_cancel]
    exact hu.sub aestronglyMeasurable_const
  have hw : AEStronglyMeasurable (fun _ => m-n) (μ.restrict S) := aestronglyMeasurable_const
  rw [show (fun z => X z-m) = (fun z => X z-n)-(fun _ => m-n) by
    funext z;rw [Pi.sub_apply];ring]
  exact (eLpNorm_sub_le hv hw (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans
    ((add_le_add hF hm).trans_eq (by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring))

end Critical.Tangent.Reading

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointDecomposePostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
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

/-- A raw entry minus just the previous time's transported diagonal. -/
def posted {i : ℕ} (hi : i < endIndex) (X : TangentV) (x : PT) :=
  d.sampleEntry (j:=i+1) hi X x - fun _ =>
    Reading.report (d.site (j:=i+1) hi).positive
      (Reading.carry (d.site (j:=i+1) hi) (d.site hi.le)
        (Reading.projected (d.seedEntry hi.le X))) x

theorem posted_eq {i : ℕ} (hi : i < endIndex) (X : TangentV) (x : PT) :
    d.posted hi X x = d.moved hi X x + d.transferError hi X x - d.transferJump hi X x := by
  funext z
  have he := d.point_decomposition hi X x z
  simp only [residue,meanChange,d.diagonal_eq hi,Reading.report_sub,Pi.sub_apply] at he
  unfold posted
  simp only [Pi.sub_apply,Pi.add_apply]
  linear_combination he

theorem posted_early {i : ℕ} (hi : i < endIndex) (X : TangentV) {F G D V T : ℝ}
    (hF : 0 ≤ F) (hD : 1 ≤ D) (hT : 0 ≤ T)
    (hr : rad (i+1)^2 ≤ D*rad i^2)
    (hm : ∀ j ≤ endIndex, |(load₀).m j X| ≤ F)
    (hz : ∀ j ≤ endIndex, ‖(load₀).z j X‖ ≤ G)
    (hv : Fourth.Thermal.Estimate (rad (i+1)^2) (d.difference X i) (rad (i+1)^2*V))
    (hpay : Reading.charge * (2*(D*F) + 2*G + V) ≤ T/8)
    (x : PT) (h₁ : eLpNorm (d.posted hi X x) 128 (d.pointLaw (i+1)) ≤ ENNReal.ofReal (T/8)) :
    eLpNorm (d.residue (j:=i+1) hi X x) 128 (d.pointLaw (i+1)) ≤ ENNReal.ofReal (T/4) := by
  let a := d.site (j:=i+1) hi
  let b := d.site (j:=i) hi.le
  let n := Reading.report a.positive (Reading.carry a b (Reading.projected (d.seedEntry hi.le X))) x
  have hm₀ := hm i hi.le
  have hm₁ := hm (i+1) hi
  have hz₀ := hz i hi.le
  have hz₁ := hz (i+1) hi
  rw [d.reading_mass _ hi.le] at hm₀
  rw [d.reading_mass _ hi] at hm₁
  rw [d.reading_matrix _ hi.le] at hz₀
  rw [d.reading_matrix _ hi] at hz₁
  have hs : a.S ≤ 1 := under ((d.radius_upper (show i+1 ≤ endIndex from hi)).trans (by linarith only [s.pos]))
  have hi₀ : a.S = rad (i+1)^2 := d.site_time (j:=i+1) hi
  have hi₁ : b.S = rad i^2 := d.site_time (j:=i) hi.le
  refine Reading.posted_residue (μ:=ν₀) (S:=(h₀).safe (level s N θ (i+1))) (W:=T)
    (X:=d.sampleEntry (j:=i+1) hi X x) (m:=d.diagonal (j:=i+1) hi X x) (n:=n)
    hT (d.residue_meas hi X x) h₁ ?_
  rw [d.diagonal_eq hi]
  unfold n
  rw [← Reading.report_sub]
  exact (Reading.posted_change a b (d.site_pair hi) (h₀).cube (d.site_matrix (j:=i+1) hi) hs
    (d.seed_released hi.le X) (d.seed_released (j:=i+1) hi X) hF hD
    (by rw [hi₀,hi₁];exact hr) (by rw [hi₁];exact hm₀) (by rw [hi₀];exact hm₁)
    hz₀ hz₁ (W:=V) (by rw [hi₀];exact hv) x).trans hpay

end Board
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoIncrementPostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}

def terminalPosted (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :=
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  b.terminalEntry (i+1) X x - fun _ =>
    Reading.report a.positive (Reading.carry a c (Reading.projected (p.expected h (r₀) X))) x

theorem posted_late {i : ℕ} (X : Column) {F G D V T : ℝ} (hF : 0 ≤ F) (hD : 1 ≤ D)
    (hT : 0 ≤ T) (hr : Real.exp (b.grid.atTime (i+1))^2 ≤ D*Real.exp (b.grid.atTime i)^2)
    (hm : ∀ j ≤ i+1, |b.terminalRows.m j X| ≤ F)
    (hz : ∀ j ≤ i+1, ‖b.terminalRows.z j X‖ ≤ G)
    (hv : Fourth.Thermal.Estimate (Real.exp (b.grid.atTime (i+1))^2)
      (b.terminalIncrement i X) (Real.exp (b.grid.atTime (i+1))^2*V))
    (hpay : Reading.charge * (2*(D*F) + 2*G + V) ≤ T/8)
    (x : UnitTorus × UnitTorus) (h₁ : eLpNorm (b.terminalPosted i X x) 128
      ((ν₀).restrict (h.safe ((level) (i+1)))) ≤ ENNReal.ofReal (T/8)) :
    eLpNorm (b.terminalCentered (i+1) X x) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal (T/4) := by
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  let n := Reading.report a.positive
    (Reading.carry a c (Reading.projected (p.expected h (r₀) X))) x
  have hm₀ := hm i (Nat.le_succ i)
  have hm₁ := hm (i+1) le_rfl
  have hz₀ := hz i (Nat.le_succ i)
  have hz₁ := hz (i+1) le_rfl
  rw [b.terminal_signal_mass] at hm₀ hm₁
  rw [b.terminal_signal_matrix] at hz₀ hz₁
  have hs : a.S ≤ 1 := under ((b.grid.interval (i+1)).2.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hi₀ : a.S = Real.exp (b.grid.atTime (i+1))^2 := by
    change Real.exp (- -b.grid.atTime (i+1))^2 = _
    rw [neg_neg]
  have hi₁ : c.S = Real.exp (b.grid.atTime i)^2 := by
    change Real.exp (- -b.grid.atTime i)^2 = _
    rw [neg_neg]
  refine Reading.posted_residue (μ:=ν₀) (S:=h.safe ((level) (i+1))) (W:=T)
    (X:=b.terminalEntry (i+1) X x) (m:=r.centerValue h (r₀) X x) (n:=n)
    hT (b.terminal_centered_meas _ X x) h₁ ?_
  unfold n Shot.centerValue
  rw [← Reading.report_sub]
  exact (Reading.posted_change a c rfl h.cube rfl hs
    (p.paired_released h b.room (r₀) X) (r.paired_released h b.room (r₀) X) hF hD
    (by rw [hi₀,hi₁];exact hr) (by rw [hi₁];exact hm₀) (by rw [hi₀];exact hm₁)
    hz₀ hz₁ (W:=V) (by rw [hi₀];exact hv) x).trans hpay

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPostedJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal

/-- Only the older projection is removed from each sample. -/
structure PostedFluctuations (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (σ : ℝ) : Prop where
  old : let X := readingVelocity (r₀) x.2.1 e
        ∀ i, ∀ h : i+1 ≤ (endIndex), ∀ z, eLpNorm (d.posted h X z) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (N^(1/50:ℝ)*σ/8)
  recent : let Y := readingVelocity (s₀) x.2.1 e
           ∀ i < p.grid.part.count, ∀ z, eLpNorm (p.terminalPosted i Y z) 128
             ((law₀).restrict (d.room.self_of_nhds.safe (g.grid.firstFace (p.grid.atTime (i+1))))) ≤
             ENNReal.ofReal (N^(1/50:ℝ)*σ/8)

private theorem posted_shift {N A θ r s : ℝ} (hn : 2 ≤ N) (ha : N ≤ A)
    (hu : A ≤ 2*N) (ht : 0 ≤ θ) (ht' : θ ≤ 1/5000)
    (hr : 0 < r) (hs : 0 < s) (h : r/s ≤ (A^θ)^2) :
    r^2 ≤ root N * s^2 := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_le_one.trans hn'
  have ha' := hp.trans ha
  have hc : A ≤ N^2 := by nlinarith only [hu,mul_le_mul_of_nonneg_right hn hp]
  rw [← div_le_iff₀ (sq_pos_of_pos hs),← div_pow]
  refine (pow_le_pow_left₀ (div_pos hr hs).le h 2).trans ?_
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
    (Real.rpow_nonneg ha' θ) (Real.rpow_le_rpow ha' hc ht) 2) 2).trans ?_
  rw [← pow_mul,← Real.rpow_mul_natCast (sq_nonneg _),← Real.rpow_natCast_mul hp]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith only [ht'] :
      (↑(2:ℕ) : ℝ)*(θ*↑(2*2:ℕ)) ≤ 1/100)

theorem PostedFluctuations.center (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hc : 1 ≤ C)
    (he : 100*C*(1+2*q.setup.loss.K) ≤ N^(1/50:ℝ))
    (hl : WarmSwitchLaw W φ m B f d₀ M)
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (hcharge : Reading.charge ≤ C) (hD : 0 ≤ C₀)
    (hB' : 100*C*(4*(1+C₀)) ≤ root N) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/5000)
    (hrows : d.ActualRows p (arcDirection b r l (σ • L)) σ C₀ K₀ H)
    (hf : d.PostedFluctuations p (arcDirection b r l (σ • L)) σ) :
    d.Fluctuations p (arcDirection b r l (σ • L)) σ := by
  have hband := coupling_band d.fit hx
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')

  have he'₁ : (1+2*q.setup.loss.K)*σ ≤ N^(1/50:ℝ)*σ/(100*C) :=
    (le_div_iff₀ (by linarith only [hc] : 0 < 100*C)).mpr
      (by linarith only [mul_le_mul_of_nonneg_right he hs.le])

  let e := arcDirection b r l (σ • L)
  let X := readingVelocity (r₀) (b r).2.1 e
  let Y := readingVelocity (s₀) (b r).2.1 e
  let S := N^(1/50:ℝ)*σ
  let Q := S/(100*C)
  have hlo : 1 ≤ root N := Real.one_le_rpow d.fit.positive.le (by norm_num)
  have hc' := zero_lt_one.trans_le hc
  have hn := zero_lt_one.trans d.fit.positive
  have hS : 0 ≤ S := by unfold S;positivity
  have hQ : 0 ≤ Q := by unfold Q;positivity
  have hR : Reading.charge * (2*(root N*(4*(1+C₀)*σ)) + 2*(max 2 (endPrice K₀ 2)*σ) + Q) ≤ S/8 := by
    have h₀ : root N^2 = N^(1/50:ℝ) := by
      rw [Tangent.Origin.root,←Real.rpow_mul_natCast hn.le];norm_num
    have h₁ : root N*(4*(1+C₀)*σ) ≤ Q := by
      unfold Q S
      rw [le_div_iff₀ (by positivity),← h₀]
      have := zero_lt_one.trans_le hlo
      linarith only [mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ root N*σ)]
    have h₂ : max 2 (endPrice K₀ 2)*σ ≤ 2*Q := by
      rw [max_mul_of_nonneg _ _ hs.le]
      have hq : σ ≤ Q := (le_div_iff₀ (by positivity : 0 < 100*C)).mpr
        (by unfold S; linarith only [mul_le_mul_of_nonneg_right t.cap hs.le])
      have hq' : endPrice K₀ 2*σ ≤ Q := (le_div_iff₀ (by positivity : 0 < 100*C)).mpr
        (by unfold S;linarith only [mul_le_mul_of_nonneg_right t.drift hs.le])
      exact max_le (by linarith only [hq]) (by linarith only [hq',hQ])
    have hu : 0 ≤ max 2 (endPrice K₀ 2) :=
      le_trans zero_le_two (le_max_left _ _)
    refine (mul_le_mul hcharge (show 2*(root N*(4*(1+C₀)*σ)) +
      2*(max 2 (endPrice K₀ 2)*σ) + Q ≤ 7*Q from by linarith only [h₁,h₂])
      (by have := zero_lt_one.trans_le hlo;positivity) hc'.le).trans ?_
    unfold Q
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_nonneg hS hc'.le]
  have hts : ∀ i < (endIndex), Fourth.Thermal.Estimate ((rtime) (i+1)^2) (d.difference X i)
      ((rtime) (i+1)^2*Q) := by
    intro i hi'
    have hc₁ := (axis_radius_range d.fit t.first d.small (Nat.le_of_lt hi')).1
    have hc₂ := (axis_radius_range d.fit t.first d.small (show i+1 ≤ (endIndex) from hi')).2
    have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
      hl hg' hsp (d.fit.pos (Nat.zero_le _)) (g.scheduled d.fit d.small (Nat.le_of_lt hi'))
      (g.scheduled d.fit d.small hi') hc₁ (d.ordered hi')
      (hc₂.trans (by linarith only [mul_nonneg q.beta.le g.pos.le]))
    dsimp only at h₁
    rw [d.slot_valid _ hi'] at h₁
    simp only [difference,meanField,min_eq_left (show i+1 ≤ (endIndex) from hi'),
      min_eq_left (Nat.le_of_lt hi')]
    exact h₁.weaken (mul_le_mul_of_nonneg_left he'₁ (sq_nonneg _))
  have htz : ∀ i < p.grid.part.count,
      Fourth.Thermal.Estimate (Real.exp (p.grid.atTime (i+1))^2)
        (p.terminalIncrement i Y) (Real.exp (p.grid.atTime (i+1))^2*Q) := by
    intro i _
    have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
      hl hg' hsp (p.grid.fit.pos (Nat.zero_le _)) (g.flat_shot p.grid i) (g.flat_shot p.grid (i+1))
      ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _)))
      (p.grid.ordered (Nat.le_succ i)) (p.grid.interval (i+1)).2
    exact h₁.weaken (mul_le_mul_of_nonneg_left he'₁ (sq_nonneg _))

  refine ⟨?_,?_⟩
  · intro X₀ i hi₀ z
    have hq := posted_shift t.largeN le_rfl (by linarith only [t.largeN] : N ≤ 2*N) hθ hθ'
      (d.fit.pos hi₀) (d.fit.pos (Nat.le_of_lt hi₀)) (t.first.bounds d.fit hi₀).2.2
    exact d.posted_early hi₀ X (show 0 ≤ 4*(1+C₀)*σ by positivity) hlo hS hq hrows.mass₁
      (fun j hj => (hrows.matrix₁ j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
      (hts i hi₀) hR z (hf.old i hi₀ z)
  intro Y₀ i hi₀ z
  have hq := posted_shift t.largeN d.fit.low d.fit.high hθ hθ'
    (Real.exp_pos (p.grid.atTime (i+1))) (Real.exp_pos (p.grid.atTime i))
    (p.grid.bounds t.last hi₀).2.2
  exact p.posted_late Y (show 0 ≤ 4*(1+C₀)*σ by positivity) hlo hS hq
    (fun j hj => hrows.mass₂ j (hj.trans hi₀))
    (fun j hj => (hrows.matrix₂ j (hj.trans hi₀)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le))
    (htz i hi₀) hR z (hf.recent i hi₀ z)

end Board
end Gauge
end Critical.Shield.Method.Vary

end

