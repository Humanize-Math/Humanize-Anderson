import Critical.SpatialRestartSlabGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabAlignedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroSlabAlignedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabAlignedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)

variable {ε D : ℝ} {n o : ℕ}

theorem exact_chilled (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (r : s.Shot y) (d : s.Shot t) (p : Ends) (z : Z₀)
    (hi : s.grid.firstFace t = s.grid.firstFace y) :
    let Q := h.contact d.bound d.arc
    let O := h.contact r.bound r.arc
    Reading.report Q.positive (b.earlierMark k X v a d z) p =
      Slab.passive Q O z (b.earlierMark k X v a r z) p := by
  intro Q O
  have hf (x : UnitTorus) : (fun z => returned Q O z (normalPulse Q x)) = chilled Q O x := by
    funext w
    have hh : Q.b.V w = O.b.V w := by
      change (h.stage (s.grid.firstFace t)).V (restore W w) = (h.stage (s.grid.firstFace y)).V (restore W w)
      rw [hi]
    rw [returned_chilled,hh,sub_self,ContinuousLinearMap.zero_apply,sub_zero]
  have hg : pulseChange Q (b.earlierJet k X v a (s.grid.firstFace y))
      (b.earlierJet k X v a (s.grid.firstFace t)) p z = 0 := by
    rw [hi,pulseChange,sub_self,ContinuousLinearMap.zero_apply,inner_zero_right]
  rw [b.warm_identity k X v a r d p z]
  rw [hg,sub_zero]
  change ((Q.S^3:ℝ):ℂ)*b.earlierRead k X v a r (fun z => returned Q O z (normalPulse Q p.1))
    (fun z => returned Q O z (normalPulse Q p.2)) z = _
  rw [hf p.1,hf p.2]
  unfold Slab.passive earlierRead
  rw [Complex.ofReal_mul,mul_assoc]

theorem grid_growth {U ε N R H : ℝ} (hU : 0 ≤ U) (hn : 1 ≤ N) (hh : 0 ≤ H)
    (hr : 0 ≤ R) (hR : R ≤ 4) :
    let Y := Real.exp (ε*N^((η₁)/2))*H
    let Z := Real.exp ((ε+U*4^5+1)*N^((η₁)/2))*H
    Y ≤ Z ∧ U*R^5*Y ≤ Z := by
  intro Y Z
  have hx := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ (η₁)/2)
  have he : 1 ≤ Real.exp ((U*4^5+1)*N^((η₁)/2)) := by
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (zero_le_one.trans hx))
  have hz : Z = Real.exp ((U*4^5+1)*N^((η₁)/2))*Y := by
    unfold Y Z
    rw [show (ε+U*4^5+1) = (U*4^5+1)+ε by ring,add_mul,Real.exp_add,mul_assoc]
  rw [hz]
  have hy : 0 ≤ Y := by unfold Y;positivity
  refine ⟨le_mul_of_one_le_left hy he,mul_le_mul_of_nonneg_right ?_ hy⟩
  have hl := le_mul_of_one_le_right (show 0 ≤ U*4^5+1 by positivity) hx
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR 5) hU).trans
    (by linarith only [hl,Real.add_one_le_exp ((U*4^5+1)*N^((η₁)/2))])

theorem grid_aligned (q : Plan β) :
    ∃ U : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {A θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w}
      (b : FlatBoard h θ D₀) {k : ℕ} {X : Column} {v : Input} {a N H ε t D : ℝ},
      1 ≤ N → 0 ≤ H → (∀ {x}, x ≤ -β*A → Alarm.Thermal.Slender x) →
      b.GridReadings k X v a N H ε t D →
      b.AlignedReadings k X v a N H (ε+U) t D := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Slab.exposed_price q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let U := (2+C)^2*(1+radialCost hκ)
  have hu : 0 ≤ U := by
    have := radialCost_nn hκ
    unfold U
    positivity
  refine ⟨U*4^5+1,?_⟩
  intro Ω _ _ _ P W φ m A θ B D₀ w s h b k X v a N H ε t D hn hh hthin hP i hi hp r
  rw [←add_assoc]
  refine ⟨b.earlier_measured k X v a r,by positivity,?_⟩
  obtain ⟨j,hj,hj',hj₀⟩ := hp
  let d := s.flat_shot b.grid j
  let Q := h.contact r.bound r.arc
  let O := h.contact d.bound d.arc
  have he : s.grid.firstFace (s.grid.logPoint (i+1)) = s.grid.firstFace (b.grid.atTime j) :=
    (first_full s hi).trans hj₀.symm
  have hw : b.grid.atTime j ∈ s.grid.arc i := by
    rw [←hj₀]
    exact d.arc
  have hq : Q.S = s.grid.t (i+1) := panel_time hi
  have ho : O.S = Real.exp (b.grid.atTime j)^2 := by
    change RealAxis.HeatSymbol.time (-(b.grid.atTime j)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hstep : Q.S/O.S ≤ 4 := by
    rw [hq,ho,div_le_iff₀ (by positivity)]
    have hb := (s.grid.onArc (Nat.lt_of_succ_lt hi).le hw).before
    change s.grid.t i ≤ RealAxis.HeatSymbol.time (-(b.grid.atTime j)) at hb
    rw [RealAxis.HeatSymbol.time,neg_neg] at hb
    exact (s.grid.step i (Nat.lt_of_succ_lt hi)).2.trans
      (mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hb (s.grid.pos _).le (by norm_num))
  obtain ⟨h₁,h₂⟩ := grid_growth (ε:=ε) hu hn hh (div_nonneg Q.positive.le O.positive.le) hstep
  intro p
  have hh : b.grid.atTime j ≤ s.grid.logPoint (i+1) := hw.2
  rcases hh.eq_or_lt with h'|h'
  · have eq {y t : ℝ} (f : s.Shot y) (g : s.Shot t) (e : y = t) :
        let T := h.contact f.bound f.arc
        let V := h.contact g.bound g.arc
        (fun z => Reading.report T.positive (b.earlierMark k X v a f z) p) =
          fun z => Reading.report V.positive (b.earlierMark k X v a g z) p := by
      subst t
      rfl
    have hr := (hP j hj hj' p).mono h₁
    rw [eq d r h'] at hr
    exact hr.mono_measure (Measure.restrict_mono (by rw [he]) le_rfl)
  have ht : Alarm.Thermal.Slender (-Q.s) := by
    change Alarm.Thermal.Slender (-(-(s.grid.logPoint (i+1))))
    rw [neg_neg]
    exact hthin ((s.grid.logPoint_mono hi.le).trans_eq (final_radius (s.sample 0)))
  have ht' : O.S < Q.S := by
    rw [ho]
    change _ < RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1)))
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_lt_pow_left₀ (Real.exp_lt_exp.mpr h') (Real.exp_pos _).le (by decide)
  have hp₀ (z : ℕ → Ω) : Decay.Prepared (Q.b.V z) (Real.exp (-Q.s)) heatCost := by
    change Decay.Prepared (Q.b.V z) (Real.exp (-(-(s.grid.logPoint (i+1))))) heatCost
    rw [neg_neg]
    exact h.prior_prepared r.bound r.arc (Real.exp_pos _) (by
      change Q.S = _
      change RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))) = _
      rw [RealAxis.HeatSymbol.time,neg_neg]) z
  have hleg := fun z => hf Q O h.cube rfl rfl ht ht'.le z (hp₀ z)
  have hm := (Slab.passive_moment ht' ht.1 hκ hleg
    (b.earlier_measured k X v a d) (hP j hj hj') p).mono h₂
  rw [←he] at hm
  refine hm.major ?_
  filter_upwards with z
  rw [b.exact_chilled k X v a d r p z he]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
