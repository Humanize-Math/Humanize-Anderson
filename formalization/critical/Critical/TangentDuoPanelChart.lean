import Critical.TangentDuoPanelPrices
import Critical.SpatialRestartSlabSpacing
import Critical.SpatialRestartSlabAligned
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance routePanelChartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelChartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}


/-- The selected fine interval is one on which a calibration was actually measured. -/
def recorded (i : ℕ) : Prop := ∃ k, (level) k = i

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_level (hl : l ∈ b.faces j) (hi : i < l) (hrec : b.recorded i) :
    (level) (b.panelIndex j i) = i := by
  obtain ⟨k,hk⟩ := hrec
  have hk' : k ≤ j := by
    by_contra! hle
    exact (not_le.mpr (hi.trans (Finset.mem_Ico.mp hl).2)) ((b.terminal_levels hle).trans_eq hk)
  have he := (b.terminal_levels (Nat.zero_le k)).trans_eq hk
  unfold panelIndex
  rw [if_pos he]
  exact le_antisymm (Nat.findGreatest_spec (P:=fun k => (level) k ≤ i) (Nat.zero_le _) he)
    (hk.ge.trans (b.terminal_levels (Nat.le_findGreatest (P:=fun k => (level) k ≤ i) hk' hk.le)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_start (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) :
    b.grid.atTime 0 ≤ s.grid.logPoint 0 + 2 * Real.log A := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : Real.exp (-A)^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [Nat.floor_le hA.le]
  have hx : Real.exp (-A) ≤ A*Real.sqrt (s.grid.t 0) := by
    apply le_of_sq_le_sq
    · rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le,s.grid.start]
      exact he.trans (mul_le_mul_of_nonneg_right hB s.startTime_pos.le)
    positivity
  rw [← Real.exp_le_exp,Real.exp_add,show 2*Real.log A=Real.log A+Real.log A by ring,
      Real.exp_add,Real.exp_log hA,Mesh.logPoint,min_eq_left (Nat.zero_le _),
      Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),b.grid.first]
  have hL : firstTime A θ ≤ -A + Real.log A := by
    linarith only [b.grid.fit.first_interval.2,Real.log_pos b.grid.fit.positive]
  refine (Real.exp_le_exp.mpr hL).trans ?_
  rw [Real.exp_add,Real.exp_log hA]
  exact (mul_le_mul_of_nonneg_right hx hA.le).trans_eq (by ring)

local notation "width₀" => f+2+2*(4*n)
local notation "raise₀" => ((width₀)+2)*(6*n+7)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_slots (hg : 20 ≤ Real.log A) (hθ : θ ≤ 1/5000000000)
    (hj : j < s.grid.k) (hn : 0 < n)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (ht : A^(width₀)*s.grid.t 0 ≤ s.grid.t (j+1)) :
    ∃ pick : Fin (2*n+1) → ℕ,
      (∀ a, b.recorded (pick a) ∧ pick a < j ∧
        A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧
        s.grid.t (j+1) ≤ A^(width₀)*s.grid.t (pick a+1)) ∧
      ∀ a r, a < r → A^2*s.grid.t (pick r+1) ≤ s.grid.t (pick a+1) := by
  let L := Real.log A
  let y := s.grid.logPoint (j+1)
  have he : y ≤ -β*A := (s.grid.logPoint_mono (show j+1 ≤ s.grid.k from hj)).trans_eq (final_radius (s.sample 0))
  have hg' : 20 ≤ L := hg
  have hp : 0 ≤ L := by linarith only [hg']
  have hv {r : ℕ} (hr : r ≤ s.grid.k) :
      s.grid.t r = Real.exp (2*s.grid.logPoint r) := by
    have hh := s.grid.logPoint_time r
    rw [min_eq_left hr,RealAxis.HeatSymbol.time,neg_neg] at hh
    rw [←hh,two_mul,Real.exp_add,sq]
  have h₀ : (f+2+8*(n:ℝ))*L + 2*s.grid.logPoint 0 ≤ 2*y := by
    rw [hv (Nat.zero_le _),hv hj,show A^(width₀) = Real.exp ((width₀ : ℕ)*Real.log A)
      by rw [Real.exp_nat_mul,Real.exp_log s.pos], ← Real.exp_add,Real.exp_le_exp] at ht
    push_cast at ht
    change _ * Real.log A + _ ≤ 2*s.grid.logPoint (j+1)
    linarith only [ht]
  have hx (a : Fin (2*n+1)) :
      ∃ i : ℕ, b.recorded i ∧ i < j ∧
        y-(f/2+3/8+7/5*(a.val:ℝ))*L ≤ s.grid.logPoint (i+1) ∧
        s.grid.logPoint (i+1) ≤ y-(f/2+1/16+7/5*(a.val:ℝ))*L := by
    let u := y-(f/2+1/8+7/5*(a.val:ℝ))*L
    have hu : u ≤ y-L/8 := by
      unfold u
      linarith only [mul_nonneg (Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val) hp,
        mul_nonneg (Nat.cast_nonneg f : (0:ℝ) ≤ f) hp]
    have hm : (a.val:ℝ) ≤ 2*(n:ℝ) := by
      exact_mod_cast (show a.val ≤ 2*n by omega)
    have h₁ : b.grid.atTime 0 ≤ u := by
      refine (b.recorded_start hB).trans ?_
      change s.grid.logPoint 0 + 2*L ≤ u
      unfold u
      linarith only [h₀,hp,mul_le_mul_of_nonneg_right hm hp,
        le_mul_of_one_le_left hp (show (1:ℝ)≤n by exact_mod_cast hn)]
    have hy : u ≤ y := hu.trans (sub_le_self _ (by positivity))
    obtain ⟨r, _, h₁, h₂⟩ := b.grid_round (by linarith) hθ h₁ (hy.trans he)
    let i := s.grid.firstFace (b.grid.atTime r)
    have hi : i ≤ j := s.grid.first_le (h₂.trans hy)
    have hw := fine_width (hi.trans_lt hj) (s.flat_shot b.grid r).arc
    change s.grid.logPoint (i+1) ≤ b.grid.atTime r+1 at hw
    have hi' : i < j := hi.lt_of_ne (by
      intro heq
      rw [heq] at hw
      change y ≤ b.grid.atTime r+1 at hw
      have hd : y-L/8+1 < y := by linarith only [hg']
      exact (not_lt.mpr hw) (lt_of_le_of_lt (add_le_add (h₂.trans hu) le_rfl) hd))
    refine ⟨i,⟨r,rfl⟩,hi',?_,?_⟩
    · have h₃ : b.grid.atTime r ≤ s.grid.logPoint (i+1) := (s.flat_shot b.grid r).arc.2
      change u-L/4 ≤ b.grid.atTime r at h₁
      unfold u at h₁
      linarith only [h₁,h₃]
    · unfold u at h₂
      linarith only [h₂,hw,hg']
  choose pick ha hi hlow hhigh using hx
  refine ⟨pick,fun a => ⟨ha a,hi a,?_,?_⟩,?_⟩
  · apply fine_scale ((hi a).trans hj) hj f
    change (f:ℝ)*L + 2*s.grid.logPoint (pick a+1) ≤ 2*y
    linarith only [hhigh a,hp,mul_nonneg (Nat.cast_nonneg a.val : (0:ℝ) ≤ a.val) hp]
  · have hm : (a.val:ℝ) ≤ 2*(n:ℝ) := by
      exact_mod_cast (show a.val ≤ 2*n by omega)
    rw [hv hj,hv ((hi a).trans hj),show A^(width₀) = Real.exp ((width₀ : ℕ)*Real.log A)
      by rw [Real.exp_nat_mul,Real.exp_log s.pos], ← Real.exp_add,Real.exp_le_exp]
    push_cast
    change 2*y ≤ _ * L + 2*s.grid.logPoint (pick a+1)
    linarith only [hlow a,hp,mul_le_mul_of_nonneg_right hm hp,
      mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hp]
  intro a r ha
  refine fine_scale ((hi r).trans hj) ((hi a).trans hj) 2 ?_
  have h₀ : (a.val:ℝ)+1 ≤ r.val := by
    exact_mod_cast (show a.val+1 ≤ r.val from ha)
  norm_num
  change 2*L + 2*s.grid.logPoint (pick r+1) ≤ 2*s.grid.logPoint (pick a+1)
  linarith only [hhigh r,hlow a,mul_le_mul_of_nonneg_right h₀ hp,hp]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem recorded_avoid {J : ℕ} {t : Finset ℕ} (ht : t.card ≤ J)
    (pick : Fin (J+1) → ℕ) (hj : j < s.grid.k) (hA : 0 < A)
    (hp : ∀ m n, m < n → A^2*s.grid.t (pick n+1) ≤ 8*s.grid.t (pick m+1)) :
    ∃ m, ∀ l ∈ t, l < j → pick m ≤ l → s.grid.t (pick m+1)/8 ≤
      s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 := by
  by_contra! h
  choose i hi hl hu hs using h
  have hh (m) : s.grid.t (i m+1) < A^2*(s.grid.t (pick m+1)/8) := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hs m)).trans_le ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le hA.le) _) (div_nonneg (s.grid.pos _).le (by norm_num))
  have hd {m n} (hmn : m < n) : i m ≠ i n := by
    intro he
    have hu' := s.grid.increasing (Nat.succ_le_succ (hu m)) ((hl m).trans hj)
    rw [he] at hu'
    linarith only [hu',hh n,hp m n hmn]
  let g (m) : t := ⟨i m,hi m⟩
  have hg : Function.Injective g := by
    intro m n he
    have hv : i m = i n := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt (fun hm => hd hm hv.symm))
      (le_of_not_gt fun hm => hd hm hv)
  have he := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at he
  omega


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_options {η ε b' κ D' : ℝ}
    (hg : 20 ≤ Real.log A) (hθ : θ ≤ 1/5000000000) (hn : 0 < n) (hf : 1 ≤ f)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) (ht : A^(width₀)*s.grid.t 0 ≤ s.grid.t (j+1))
    (hj : j < s.grid.k) (hk : j ≤ k)
    (he : 0 ≤ ε) (hb : 0 ≤ b') (hp : FrozenWindow s (width₀) n b' K η C ε D' κ o) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < j,
      (∀ a, b.recorded (pick a)) ∧
      (∀ a, A^f*s.grid.t (pick a+1) ≤ s.grid.t (j+1) ∧ s.grid.t (j+1) ≤ A^(width₀)*s.grid.t (pick a+1)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (width₀) A →
        ∀ x : UnitTorus, ∃ a : Fin (2*n+1), ∀ (v : Input) (U : Op) (V : ℕ → Op)
          {c Z : ℝ}, 0 ≤ c → h.FrozenFollows z v V (pick a) j →
          (∀ r ∈ Finset.Icc (pick a) j, ‖V r‖ ≤ Z) →
          c * ‖h.frozenVectorRate j z v U x‖ ≤
            A^(raise₀)*Real.exp (-η*A)*(c*‖kinetic v.2.1‖) +
            A^(raise₀)*(c*h.frozenEarly j ((hi a).trans hj) z x v V η Z) +
            c*‖h.frozenVectorRate j z 0 (U-V j) x‖ := by
  obtain ⟨pick,hp₀,hs⟩ := b.recorded_slots hg hθ hj hn hB ht
  refine ⟨pick,fun i => (hp₀ i).2.1,fun i => (hp₀ i).1,fun i => (hp₀ i).2.2,?_⟩
  intro z hc x
  obtain ⟨u,hu,hu'⟩ := hc j hk hj x
  obtain ⟨a,ha'⟩ := recorded_avoid (show u.card ≤ 2*n by omega) pick hj s.pos
    (fun m r hm => (hs m r hm).trans (le_mul_of_one_le_left (s.grid.pos _).le (by norm_num)))
  have ha : h.FrozenVacant z x (A^2*Real.sqrt (s.grid.t (j+1)))
      (s.grid.t (pick a+1)/8) (pick a) j := by
    intro l hl he v hv
    obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
    have hg : s.grid.t (j+1) ≤ A^(width₀)*s.grid.t (l+1) :=
      (hp₀ a).2.2.2.trans (mul_le_mul_of_nonneg_left
        (s.grid.increasing (Nat.succ_le_succ hi) (hl'.trans hj)) (pow_nonneg s.pos.le _))
    have hv' : dist v x ≤ (A^2+1)*Real.sqrt (s.grid.t (j+1)) := by
      rw [add_mul,one_mul]
      exact hv.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
        (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt
          (s.grid.increasing (Nat.succ_le_succ hl'.le) hj))))
    by_contra hne
    exact (not_lt.mpr (ha' l (hu' l hl' hg v hv' hne) hl' hi)) he
  refine ⟨a,?_⟩
  intro v U V c Z hs hV hZ
  have hu := h.frozen_cascade hj (hp₀ a).2.1 z v V he hb hp hk
    ((mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A)
      (by omega : f ≠ 0)) (s.grid.pos (pick a+1)).le).trans (hp₀ a).2.2.1)
    (hp₀ a).2.2.2 hc x ha hV hZ
  refine (mul_le_mul_of_nonneg_left (h.frozen_recent hj z v U (V j) x) hs).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hu hs).trans_eq ?_) le_rfl
  dsimp only [frozenEarly,Board.area]
  rw [←pow_mul]
  ring


theorem recorded_read (q : Plan β) :
    ∃ U₀ : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {A θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w}
      (b : FlatBoard h θ D₀) {j i d₀ : ℕ} {X : Column} {v : Input} {a H : ℝ},
      U₀ ≤ A → 0 ≤ H → 2 ≤ d₀ → (∀ {x}, x ≤ -β*A → Alarm.Thermal.Slender x) →
      ∀ hi : i+1 < s.grid.k, s.grid.firstFace (b.grid.atTime j) = i →
      (∀ p : Ends, Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace (b.grid.atTime j)))) 128
        (fun z => Reading.report (h.contact (s.flat_shot b.grid j).bound
          (s.flat_shot b.grid j).arc).positive
          (b.earlierMark j X v a (s.flat_shot b.grid j) z) p) (A*H)) →
      let r := s.full_trial hi
      ∀ p : Ends, Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1))))) 128
        (fun z => Reading.report (h.contact r.bound r.arc).positive
          (b.earlierMark j X v a r z) p) (A^d₀*H) := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Slab.exposed_price q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let U := (2+C)^2*(1+radialCost hκ)
  have hu : 0 ≤ U := by
    have := radialCost_nn hκ
    unfold U
    positivity
  refine ⟨U*4^5,?_⟩
  intro Ω _ _ _ P W φ m A θ B D₀ w s h b j i d₀ X v a H hU hh hd₀ hthin hi hj₀ hP r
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
  have h₀ : A^2*H ≤ A^d₀*H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [s.large]) hd₀) hh
  have h₁ : A*H ≤ A^d₀*H :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A) (by decide)) hh).trans h₀
  have h₂ : U*(Q.S/O.S)^5*(A*H) ≤ A^d₀*H := by
    refine le_trans ?_ h₀
    rw [sq A,mul_assoc A]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg Q.positive.le O.positive.le) hstep 5) hu).trans hU)
        (mul_nonneg s.pos.le hh)
  intro p
  have hh : b.grid.atTime j ≤ s.grid.logPoint (i+1) := hw.2
  rcases hh.eq_or_lt with h'|h'
  · have eq {y t : ℝ} (f : s.Shot y) (g : s.Shot t) (e : y = t) :
        let T := h.contact f.bound f.arc
        let V := h.contact g.bound g.arc
        (fun z => Reading.report T.positive (b.earlierMark j X v a f z) p) =
          fun z => Reading.report V.positive (b.earlierMark j X v a g z) p := by
      subst t
      rfl
    have hr := (hP p).mono h₁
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
    (b.earlier_measured j X v a d) (hP) p).mono h₂
  rw [←he] at hm
  refine hm.major ?_
  filter_upwards with z
  rw [b.exact_chilled j X v a d r p z he]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


