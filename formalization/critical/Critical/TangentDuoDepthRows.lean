import Critical.TangentDuoDepth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

def ShortRows (X : Column) (N H d : ℝ) : Prop :=
  ∀ j < endIndex, -A/100-(d+1)*Real.log A ≤ rtime j →
    ∀ {y : ℝ}, y ∈ Icc (rtime j) (rtime (j+1)) → y < -β*A →
    ∀ r : s.Shot y, b.observedDepth j X r ≤ Real.sqrt (Cubic.Warm.reach N)*H

/-- Cost of adding or removing recent rotations at the same physical time. -/
structure RollPrice (X : Column) (v : Input) (N H ε d : ℝ) : Prop where
  read : ∀ {i k : ℕ}, i ≤ k → k ≤ endIndex →
    (∀ j ∈ Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) →
    ∀ {y : ℝ}, y < -β*A → y ≤ rtime i+(d+1)*Real.log A →
    ∀ r : s.Shot y,
      (b.observedDepth k X r ≤ A*H →
        b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H) ∧
      (b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H →
        b.observedDepth k X r ≤ Real.exp (ε*N^((η₁)/2))*H)
  live : ∀ {i k : ℕ}, i ≤ k → k ≤ endIndex →
    (∀ j ∈ Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) →
    ∀ {t : ℝ}, t < -β*A → t ≤ rtime i+(d+1)*Real.log A →
    ∀ {l : ℕ} (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
    let a := Shot.factor A (r₀) x.2.1 X
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
      (Real.exp (β*A/256)*H/(radiusTime t)^3) →
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p)
      (Real.exp (β*A/128)*H/(radiusTime t)^3)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cutIndex_between (_hk : k < endIndex)
    (hu : y ∈ Icc (b.grid.atTime i) (b.grid.atTime (k+1))) (hi : i ≤ k) :
    i ≤ b.cutIndex y k ∧ b.cutIndex y k ≤ k ∧
    y ∈ Icc (b.grid.atTime (b.cutIndex y k)) (b.grid.atTime (b.cutIndex y k+1)) := by
  let j := b.cutIndex y k
  have hc : j ≤ k := b.cutIndex_le y k
  refine ⟨Nat.le_findGreatest (P:=fun u => b.grid.atTime u ≤ y) hi hu.1,hc,
    Nat.findGreatest_spec (P:=fun u => b.grid.atTime u ≤ y) hi hu.1,?_⟩
  change y ≤ b.grid.atTime (j+1)
  rcases hc.eq_or_lt with he|he
  · rw [he]
    exact hu.2
  · apply le_of_not_gt
    intro hy
    have : j+1 ≤ j :=
      Nat.le_findGreatest (P:=fun u => b.grid.atTime u ≤ y) (show j+1 ≤ k from he) hy.le
    omega

variable {b}

/-- Each time uses the most recent rotation for the short test. A single
earlier grid index accounts for all observations in the longer window. -/
theorem ShortRows.pulsed
    (hprice : b.ShortRows X N H d)
    (hθ : θ ≤ 1/2) (hd : 32 ≤ d) (hg : 2 ≤ Real.log A) (hl : (d+1)*Real.log A ≤ A/2)
    (hH : 0 ≤ H) (hv : forward (r₀) x.2.1 X = v)
    (hp : Real.sqrt (Cubic.Warm.reach N) ≤ A) (hmv : b.RollPrice X v N H ε d)
    (h₈ : let a := Shot.factor A (r₀) x.2.1 X
          ∀ {i : ℕ} {t : ℝ}, t ∈ Ico (-A/100) (-β*A) →
          (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) →
          b.PastReadings i X v a N H ε t d →
          ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
            dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
            Capped ((ν₀).restrict (h₀.safe l)) 8
              (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
              (Real.exp (β*A/256)*H/(radiusTime t)^3)) :
    b.Pulsed X v (Shot.factor A (r₀) x.2.1 X) N H ε := by
  intro k hk t ht ht'
  let u := t-d*Real.log A
  have ha : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
  have hu : u ∈ Icc (firstTime A θ) (b.grid.atTime k) := by
    obtain ⟨_,hu'⟩ := b.grid.part.widths k hk
    have hh : b.grid.atTime (k+1) - b.grid.atTime k ≤ θ*Real.log A+1 := by
      rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show k+1 ≤ endIndex from hk),
        min_eq_left hk.le]
      exact hu'
    constructor
    · exact b.grid.fit.first_interval.2.trans (by
        unfold u
        linarith only [ht'.1,hl,ha,hg])
    · unfold u
      linarith only [hh,ht.2,hg,
        mul_le_mul_of_nonneg_right (show θ ≤ d-1 by linarith only [hθ,hd])
          (show 0 ≤ Real.log A by linarith only [hg])]
  let i := b.cutIndex u k
  have hi : i ≤ k := b.cutIndex_le u k
  obtain ⟨h₁,h₂⟩ := b.cutIndex_bounds hk hu
  have h₃ : t ≤ b.grid.atTime i + (d+1)*Real.log A := by
    change u - _ ≤ b.grid.atTime i at h₁
    unfold u at h₁
    linarith only [hg,h₁,mul_le_mul_of_nonneg_right hθ
      (show 0 ≤ Real.log A by linarith only [hg])]
  have hm : b.grid.atTime i ≤ t-d*Real.log A := h₂
  have hc : -A/100-(d+1)*Real.log A ≤ b.grid.atTime i := by
    linarith only [ht'.1,h₃]
  have hi₀ : (level) i ≤ s.grid.firstFace (t-d*Real.log A) := by
    have hshot := s.flat_shot b.grid i
    have hv : s.grid.logPoint 0 ≤ u :=
      (s.grid.logPoint_mono (Nat.zero_le _)).trans (hshot.arc.1.trans h₂)
    have hw : u ≤ s.grid.logPoint s.grid.k :=
      hu.2.trans ((b.grid.interval k).2.trans_eq (final_radius (s.sample 0)).symm)
    exact s.grid.first_le (h₂.trans (s.grid.first_spec hv hw).2.2)
  have hg₀ : 0 ≤ Real.log A := by linarith only [hg]
  have hD : 1 ≤ d*Real.log A := by
    linarith only [hg,mul_le_mul_of_nonneg_right hd hg₀]
  have hu₁ : b.grid.atTime i ≤ t-1 := by linarith only [hm,hD]
  let r := b.cutIndex (t-1) k
  obtain ⟨hir,hrk,hr⟩ := b.cutIndex_between (i:=i) (y:=t-1) hk
    ⟨hu₁,(sub_le_self t zero_le_one).trans ht.2⟩ hi
  have hh (j : ℕ) (hij : i ≤ j) :
      -A/100-(d+1)*Real.log A ≤ b.grid.atTime j :=
    hc.trans (b.grid.ordered hij)
  have hits (u : ℕ) (hu' : u ≤ k) : ∀ j ∈ Ico i u,
      b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H := by
    intro j hj
    have hjk : j ≤ k := hj.2.le.trans hu'
    have hlt : b.grid.atTime j < -β*A := ((b.grid.ordered hjk).trans ht.1).trans_lt ht'.2
    exact (hprice j (hjk.trans_lt hk) (hh j hj.1)
      ⟨le_rfl,b.grid.ordered (Nat.le_succ j)⟩ hlt _).trans (mul_le_mul_of_nonneg_right hp hH)
  have back (y : ℝ) (hy : y ∈ Icc (t-d*Real.log A) t) (f : s.Shot y) :
      b.observedDepth i X f ≤ Real.exp (ε*N^((η₁)/2))/2*H := by
    obtain ⟨hij,hjk,hc'⟩ := b.cutIndex_between (i:=i) (y:=y) hk
      ⟨hm.trans hy.1,hy.2.trans ht.2⟩ hi
    have hlt := hy.2.trans_lt ht'.2
    exact (hmv.read hij (hjk.trans hk.le) (hits _ hjk) hlt (hy.2.trans h₃) f).1
      ((hprice _ (hjk.trans_lt hk) (hh _ hij) hc' hlt f).trans (mul_le_mul_of_nonneg_right hp hH))
  have past : b.PastReadings i X v (Shot.factor A (r₀) x.2.1 X) N H ε t d := by
    intro y hy f
    apply (b.observedDepth_iff i X f hv (by positivity)).mp
    exact (back y hy f).trans (mul_le_mul_of_nonneg_right
      (half_le_self (Real.exp_pos _).le) hH)
  refine ⟨r,hrk,?_,?_,?_⟩
  · intro f
    have htime : t-32*Real.log A ∈ Icc (t-d*Real.log A) t :=
      ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hd hg₀) _, sub_le_self _ (by positivity)⟩
    exact (b.observedDepth_iff r X f hv (by positivity)).mp
      ((hmv.read hir (hrk.trans hk.le) (hits _ hrk) (htime.2.trans_lt ht'.2)
        (htime.2.trans h₃) f).2 (back _ htime f))
  · intro f
    exact (b.observedDepth_iff r X f hv (by positivity)).mp
      (hprice r (hrk.trans_lt hk) (hh r hir) hr
        ((sub_le_self t zero_le_one).trans_lt ht'.2) f)
  · intro l hb hl' ht'' p hdist
    have he := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at he
    rw [b.grid.last] at he
    exact hmv.live hir (hrk.trans hk.le) (hits _ hrk) ht'.2 h₃ hl' ht'' p
      (h₈ ht' (Or.inr hi₀) past (hb.2.trans he) hl' ht'' p hdist)


local notation "η₀" => ((η₁)/8)

theorem reach_below {N A : ℝ} (hN : 1 ≤ N) (hA : N ≤ A) : Real.sqrt (Cubic.Warm.reach N) ≤ A := by
  refine le_trans (b := N) (Real.sqrt_le_iff.mpr ⟨le_trans zero_le_one hN,?_⟩) hA
  unfold Cubic.Warm.reach
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

/-- A fixed power and an exponent with one eighth the available power
fit both the discarded-coordinate estimate and the exceptional-set price. -/
theorem roll_scales {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (L : ℝ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
      let P := (Real.exp (A^(η₀)) + 11*L^2)*A^o
      A+P ≤ Real.exp (ε*N^((η₁)/2))/2 ∧
        Real.exp (β*A/256)+P ≤ Real.exp (β*A/128) := by
  have hη : 0 < (η₀) := by norm_num
  have hη' : 0 < (η₁)/2-(η₀) := by norm_num
  have hη'' : 0 < 1-(η₀) := by norm_num
  have hg := ((isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.const_mul (o:ℝ))
  have hg' := (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  rw [mul_zero] at hg
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1 ((hg.eventually (ge_mem_nhds zero_lt_one)).and
    ((hg'.eventually (ge_mem_nhds zero_lt_one)).and
      (((tendsto_rpow_atTop hη'').eventually (eventually_ge_atTop (1280/β))).and
        ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hη)).eventually
          (eventually_ge_atTop (max 4 (11*L^2)))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hη').eventually (eventually_ge_atTop (10/ε))]
    with N hn hn' hd A hA hu
  let E := Real.exp (A^(η₀))
  have hN : 0 < N := zero_lt_one.trans_le hn'
  have ha := hN.trans_le hA
  have hay : 0 < A^(η₀) := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h₀ A (hn.trans hA)
  change max 4 (11*L^2) ≤ E at h₄
  have hE := (le_max_left _ _).trans h₄
  have h₅ := (le_max_right _ _).trans h₄
  have h₆ : A^o ≤ E := by
    change (o:ℝ) * (Real.log A / A^(η₀)) ≤ 1 at h₁
    rw [← mul_div_assoc,div_le_iff₀ hay, one_mul] at h₁
    unfold E
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha, mul_comm, Real.exp_le_exp]
    exact h₁
  have h₇ : A ≤ E := by
    change Real.log A / A^(η₀) ≤ 1 at h₂
    exact (Real.log_le_iff_le_exp ha).mp (by simpa only [one_mul] using (div_le_iff₀ hay).mp h₂)
  have h₈ : 5*A^(η₀) ≤ ε*N^((η₁)/2) := by
    have hc : (2:ℝ)^(η₀) ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (η₀) ≤ 1))
    have ht := (div_le_iff₀ hε).mp hd
    have hb : A^(η₀) ≤ 2*N^(η₀) := by
      refine (Real.rpow_le_rpow ha.le hu hη.le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [show (η₁)/2 = (η₀)+((η₁)/2-(η₀)) by ring,Real.rpow_add hN]
    linarith only [hb,mul_le_mul_of_nonneg_left ht (show 0 ≤ N^(η₀) by positivity)]
  have h₉ : 5*A^(η₀) ≤ β*A/256 := by
    have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hβ).mp h₃) hay.le
    rw [←mul_assoc, ← Real.rpow_add ha, show (η₀)+(1-(η₀)) = 1 by ring, Real.rpow_one] at ht
    linarith only [ht]
  intro P
  have hE₀ := ha.trans_le h₇
  have he : 8*E^2 ≤ E^5 := by
    have hm : 8 ≤ E^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hE 3
      linarith
    calc
      _ ≤ E^3*E^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = _ := by ring
  have hP : P ≤ 2*E^2 := by
    refine le_trans (b:=(E+E)*E) ?_ (by exact le_of_eq (by ring))
    exact mul_le_mul (add_le_add le_rfl h₅) h₆ (by positivity) (by positivity)
  have heq : E^5 = Real.exp (5*A^(η₀)) := by
    unfold E
    rw [← Real.exp_nat_mul]
    norm_num
  constructor
  · have hf : E ≤ E^2 := by nlinarith only [hE]
    linarith only [he,hP,hf,h₇,heq,Real.exp_le_exp.mpr h₈,sq_nonneg E]
  · have hf : E^5 ≤ Real.exp (β*A/256) := heq.le.trans (Real.exp_le_exp.mpr h₉)
    have hq : 2 ≤ Real.exp (β*A/256) := by linarith only [he,hf,hE, sq_nonneg (E-1)]
    rw [show β*A/128 = β*A/256+β*A/256 by ring, Real.exp_add]
    nlinarith only [hq,he,hP,hf,sq_nonneg E]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
