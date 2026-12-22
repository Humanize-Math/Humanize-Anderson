import Critical.TangentDuoGridScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoMeshLagFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- An observation at the last available grid time just before the long comparison. -/
def GridOld (k : ℕ) (X : Column) (v : Input) (a N H ε t : ℝ) : Prop :=
  ∃ y ∈ Icc (t-33*Real.log A) (t-32*Real.log A), ∃ r : s.Shot y, ∀ p : Ends,
    Capped ((ν₀).restrict (h₀.safe (s.grid.firstFace y))) 128
      (fun z => Reading.report (h₀.contact r.bound r.arc).positive
        (b.earlierMark k X v a r z) p) (Real.exp (ε*N^((η₁)/2))*H)

def GridPulse (X : Column) (v : Input) (a N H ε : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (rtime k) (rtime (k+1)), t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, b.GridOld i X v a N H ε t ∧ b.GridOne i X v a N H t ∧
      ∀ l ∈ Set.Icc (indices k) (indices (k+1)), ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
        (p : Ends), dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
          Capped ((ν₀).restrict (h₀.safe l)) 8
            (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
            (Real.exp (β*A/128)*H/(radiusTime t)^3)

variable {b}

/-- The two comparison radii are rounded independently. The older Gaussian
direction is charged once against the observations between them. -/
theorem grid_pulsed
    (hprice : ∀ j ≤ endIndex, b.observedDepth j X (s.flat_shot b.grid j) ≤ H)
    (hθ : θ ≤ 1/5000000000) (hd : 33 ≤ d) (hg : 10000000000 ≤ Real.log A) (hl : (d+1)*Real.log A ≤ A/2)
    (hH : 0 ≤ H) (hv : forward (r₀) x.2.1 X = v)
    (hn : 1 ≤ N) (hmv : b.RollPrice X v N H ε d)
    (h₈ : let a := Shot.factor A (r₀) x.2.1 X
          ∀ {i : ℕ} {t : ℝ}, t ∈ Ico (-A/100) (-β*A) →
          (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) →
          b.GridReadings i X v a N H ε t d →
          ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
            dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
            Capped ((ν₀).restrict (h₀.safe l)) 8
              (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
              (Real.exp (β*A/256)*H/(radiusTime t)^3)) :
    b.GridPulse X v (Shot.factor A (r₀) x.2.1 X) N H ε := by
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
  let y := t-32*Real.log A
  let j := b.cutIndex y k
  obtain ⟨hij,hjk,hj⟩ := b.cutIndex_between (i:=i) (y:=y) hk
    ⟨hm.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show 32 ≤ d by linarith only [hd]) hg₀) _),
      (sub_le_self _ (by positivity)).trans ht.2⟩ hi
  have hh (n : ℕ) (hn' : n ≤ k) :
      b.grid.atTime (n+1)-b.grid.atTime n ≤ θ*Real.log A+1 := by
    have hu' := (b.grid.part.widths n (hn'.trans_lt hk)).2
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left
      (Nat.succ_le_of_lt (hn'.trans_lt hk)),min_eq_left (hn'.trans hk.le)]
    exact hu'
  have gap := mul_le_mul_of_nonneg_right hθ hg₀
  have ha₁ : 1 ≤ A := by linarith only [s.large]
  have hits {u : ℕ} (hu' : u ≤ endIndex) : ∀ j ∈ Ico i u,
      b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H :=
    fun j hj => (hprice j (hj.2.le.trans hu')).trans (le_mul_of_one_le_left hH ha₁)
  have read (u : ℕ) (hu' : u ≤ endIndex) (hu₀ : i ≤ u)
      (hu₁ : b.grid.atTime u ≤ t) :
      b.observedDepth i X (s.flat_shot b.grid u) ≤ Real.exp (ε*N^((η₁)/2))/2*H :=
    (hmv.read hu₀ hu' (hits hu') (hu₁.trans_lt ht'.2) (hu₁.trans h₃)
      (s.flat_shot b.grid u)).1 ((hprice u hu').trans (le_mul_of_one_le_left hH ha₁))
  have past : b.GridReadings i X v (Shot.factor A (r₀) x.2.1 X) N H ε t d := by
    intro n hn' hy
    apply (b.observedDepth_iff i X (s.flat_shot b.grid n) hv (by positivity)).mp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (half_le_self (Real.exp_pos _).le) hH)
    rcases le_total i n with h|h
    · exact read n hn' h hy.2
    have he := (b.grid.ordered h).antisymm (hm.trans hy.1)
    have aux {z : ℝ} (f : s.Shot z) (hz : z = b.grid.atTime i) :
        b.observedDepth i X f = b.observedDepth i X (s.flat_shot b.grid i) := by
      subst z
      rfl
    rw [aux _ he]
    exact read i (hi.trans hk.le) le_rfl (he.ge.trans hy.2)
  have hr₀ := hrk.trans hk.le
  have hj₀ := hjk.trans hk.le
  have hy : y ≤ t := sub_le_self _ (by positivity)
  have hyt : b.grid.atTime j ≤ t := hj.1.trans hy
  refine ⟨r,hrk,?_,?_,?_⟩
  · have hh' : t-33*Real.log A ≤ b.grid.atTime j := by
      have hy' : t-32*Real.log A ≤ b.grid.atTime (j+1) := hj.2
      linarith only [hy',hh j hjk,gap,hg]
    exact ⟨_,⟨hh',hj.1⟩,s.flat_shot b.grid j,
      (b.observedDepth_iff r X (s.flat_shot b.grid j) hv (Y:=Real.exp (ε*N^((η₁)/2))*H) (by positivity)).mp
        ((hmv.read hir hr₀ (hits hr₀) (hyt.trans_lt ht'.2)
          (hyt.trans h₃) (s.flat_shot b.grid j)).2 (read j hj₀ hij hyt))⟩
  · have hh' : t-b.grid.atTime r ≤ Real.log A / 2000000000 := by
      linarith only [hr.2,hh r hrk,gap,hg]
    refine ⟨_,hr.1,hh',s.flat_shot b.grid r,
      (b.observedDepth_iff r X (s.flat_shot b.grid r) hv (Y:=Real.sqrt (Cubic.Warm.reach N)*H) (by positivity)).mp ?_⟩
    exact (hprice r hr₀).trans (le_mul_of_one_le_left hH
      (Real.one_le_sqrt.mpr (Real.one_le_rpow hn (by norm_num))))
  · intro l hb hl' ht'' p hdist
    have he := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at he
    rw [b.grid.last] at he
    exact hmv.live hir hr₀ (hits hr₀) ht'.2 h₃ hl' ht'' p
      (h₈ ht' (Or.inr hi₀) past (hb.2.trans he) hl' ht'' p hdist)

variable (b)

def GridLagged (X : Column) (v : Input) (a N H ε : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (b.grid.atTime k) (b.grid.atTime (k+1)),
    t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, b.GridOld i X v a N H ε t ∧
      ∀ l ∈ Set.Icc ((level) k) ((level) (k+1)), ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
        (p : Ends), dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
          let V := h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p
          Capped ((ν₀).restrict (h₀.safe l)) 4 V (Cubic.Warm.reach N*H/(radiusTime t)^3/4) ∧
          Capped ((ν₀).restrict (h₀.safe l)) 8 V (Real.exp (β*A/128)*H/(radiusTime t)^3)

theorem grid_local_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hd : DecisionJets W φ m B)
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) (P₀ : LensCharges q) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ (η₁) →
    ∀ᶠ N in atTop, ∀ {A H c F : ℝ} {x : State} {s : Gauge W φ m B A}
      {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      N ≤ A → A ≤ 2*N → 0 < H → 160 ≤ F → 0 < c → c ≤ P₀.κ/6000 →
      c*(163850*focusRatio m) ≤ β/128 → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      |a| ≤ H → b.GridLagged X v a N H (P₀.κ/12000) → b.LocalWindow X v a N H c F := by
  filter_upwards [Room.physical_inner W φ m 34 family hh hB hδ hβ hT] with R hn
  filter_upwards [hn] with J hn
  intro θ hθ hθ'
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (hn.and ((terminal_size W φ m B hnorm (by linarith only [hh])).and
      (Room.terminal_rings W φ m B)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    grid_quiet W φ m B hd P₀ hθ (2*historyExponent m+60) (163850*focusRatio m)]
    with N h₁ hN hφ hm hq
  intro A H c F x s h D₀ b hs hx hr hA hA' hH hF hc hc' hc'' hg X v hv a ha hh'
  obtain ⟨hn,hsz,hscale⟩ := h₀' A (h₁.trans hA)
  intro k hk t ht hy
  obtain ⟨i,hi,hu,hh''⟩ := hh' k hk t ht hy
  have he := hsz b hH.le hg hv (X:=X) ha i
  refine ⟨i,hi,?_⟩
  intro l hl hl' ht'
  have hu' : l < s.grid.k := by
    by_contra! hle
    have hu : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    exact (not_le.mpr hy.2) (hu.ge.trans ((s.grid.logPoint_mono hle).trans ht'.1))
  have hki := (b.terminal_levels hi).trans hl.1
  have hl₀ : l ≤ s.grid.firstFace (-β*A) := by
    have h₃ := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at h₃
    rw [b.grid.last] at h₃
    exact hl.2.trans h₃
  obtain ⟨hpos,hdep,hγ⟩ := focusRatio_ge m
  have htj := he.2 l hl'
  rw [←mul_assoc 2] at htj
  refine b.terminal_focused hd i X (neg_neg A).ge hu' hki (hφ.trans hA) (hm.trans hA) ht'
    (hscale.2 h hu' ht' hy.2.le) hpos hdep hγ hH.le he.1 htj hN hA ?_
  intro p hp
  obtain ⟨h₄,h₈⟩ := hh'' l hl hu' ht' p hp
  refine ⟨h₄,hn h hx hr hl₀ hu' ht' hN hA hA' hθ' (by norm_num) (by norm_num)
    hF hc hc'' hH.le h₈ ?_⟩
  obtain ⟨y,hy₀,hold,hrow⟩ := hu
  refine hq b hs hA hA' (neg_neg A).ge hH (by linarith only [hF] : 1 ≤ F) hc' he
    hu' ht' hy hki hy₀ hold ⟨b.earlier_measured i X v a hold,?_,hrow⟩ p hp
  positivity

theorem grid_restore (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hd : DecisionJets W φ m B)
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A H ε : ℝ} {x : State} {s : Gauge W φ m B A}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      N ≤ A → A ≤ 2*N → 0 < H → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      |a| ≤ H → b.GridPulse X v a N H ε → b.GridLagged X v a N H ε := by
  obtain ⟨P₀⟩ := Room.lens_charges q
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) family hh hB hδ hβ hT)
  filter_upwards [hh₀] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (hj.and (terminal_size W φ m B hnorm (by linarith only [hh])))
  filter_upwards [eventually_ge_atTop A₀,
    grid_four W φ m B hd P₀ (2*historyExponent m+60) (163850*focusRatio m)]
    with N hn hq
  intro A H ε x s h θ D₀ b hs hx hy hA hA' hH hg X v hv a ha hp
  obtain ⟨hact,hsz⟩ := h₀' A (hn.trans hA)
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have he₁ := s.grid.first_spec he₀ hstop.ge
  have r : s.Shot (-β*A) := ⟨he₁.1,he₁.2⟩
  specialize hact s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at hact
  have h₀'' : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    hact s le_rfl rfl hx r le_rfl hy
  intro k hk t ht hy'
  obtain ⟨i,hi,hu,ho,h₈⟩ := hp k hk t ht hy'
  refine ⟨i,hi,hu,?_⟩
  intro l hl hl' ht' p hp'
  have hl₀ : l ≤ s.grid.firstFace (-β*A) := by
    have h₃ := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
    change s.grid.firstFace (b.grid.atTime (k+1)) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at h₃
    rw [b.grid.last] at h₃
    exact hl.2.trans h₃
  have hsize := hsz b hH.le hg hv (X:=X) ha i
  have hrow := h₈ l hl hl' ht' p hp'
  exact ⟨hq b hs hA hA' hH hsize hl' ht' hy' (fun j hj => h₀'' j (hj.trans_le hl₀))
    ho p hp' hrow,hrow⟩
end FlatBoard
open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}

local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm

open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even

variable {a₀ : ℝ}

theorem SensorSetup.grid_pulse {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀),
      (let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
       let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 Y
       e ≠ 0 → p.GridPulse Y (0,e,0) a N H ε) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ := by
  obtain ⟨c,hc,he⟩ := h.compensated hcover hsc hB family hnorm hT hh hδ hβ hg hd
  obtain ⟨P₀⟩ := Room.lens_charges q
  let D := 163850*focusRatio m
  have hD₀ : 0 < D := by
    have := (focusRatio_ge m).1
    unfold D
    positivity
  have hβ' := q.beta
  have hκ := P₀.hκ
  refine ⟨P₀.κ/12000,min c (min (P₀.κ/6000) (min (β/32) (β/128/D))),by positivity,by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [he,FlatBoard.grid_local_window W φ m hd hB family hnorm hT hh hδ hβ P₀,
    FlatBoard.grid_restore W φ m hd hB family hnorm hT hh hδ hβ,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT h.half hsc)]
    with R he hw h₄ hs
  filter_upwards [he,hw,h₄,ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J he hw h₄ hs hJ
  intro θ M hθ ht'
  obtain ⟨F,hF,hpass⟩ := he θ M hθ ht'
  refine ⟨max F 160,le_max_right _ _,?_⟩
  intro C f d₀ hC hf hf' hd₀
  have hf₁ := hf'.trans (min_le_left _ _)
  have hf₂ := hf'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf₃ : f*D ≤ β/128 := (le_div_iff₀ hD₀).mp (hf'.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hd₁ := (le_max_left _ _).trans hd₀
  have hd₂ := (le_max_right _ _).trans hd₀
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hs.and
    (FlatBoard.terminal_checks W φ m B hnorm (by linarith only [hh])))
  filter_upwards [hpass C f hC hf,hw hθ (ht'.trans (by norm_num)),h₄,flat_growth hf,
    eventually_ge_atTop S,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N he hw' h₄ hr' hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X H hD hrun D₀ p hprice
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A x) P (-A/100) (2*R) := by
    apply (s.through s x le_rfl rfl hcut).mpr
    exact fun i hi t ht₀ ht₁ => hrun i hi t ht₀ (ht₁.trans hcut.le)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨h₁,h₃⟩ := hS A (hA.trans d.fit.low)
  obtain ⟨hlive,hswap⟩ := he d hsig hline hP hr hg hq (L:=L) (v:=v) hσ hm hL hl hD hroll
  have hH := (macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw).1
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hgoal : FlatBoard.TerminalGoal d.room.self_of_nhds e N σ f d₀ f := by
    refine d.local_arc p hβ hσ hm (L:=L) hL (v:=v) hl hJ h₂ hg hw
      (hr' d.fit.low hσ.le) (h₁ d.room.self_of_nhds hs' hrun) h₃ ?_
    intro ee Y a he' hv ha
    exact hw' p (fun _ hl => hsig.mask hl) hs' hrun d.fit.low d.fit.high
      (hσ.trans_le hH) hd₂ hf hf₂ hf₃ hs₀ hv ha
      (h₄ p (fun _ hl => hsig.mask hl) hs' hrun d.fit.low d.fit.high (hσ.trans_le hH) hs₀ hv ha (hprice he'))
  obtain ⟨hp,hq'⟩ := d.join_compensated (e:=e) (N:=N) (σ:=σ) (c:=f) (F:=d₀) hβ
    ⟨by
      intro l hl hl' y hy hy'
      obtain ⟨Γ,I,hΓ,n,a,q,hq⟩ := hlive l hl hl' hy hy'
      exact ⟨Γ,I,hΓ,n,a,q,fun z => (hq z).weaken d.fit.positive.le hf₁ hd₁
        (by linarith only [hd₂])⟩,hswap⟩ hgoal
  refine ⟨fun n hn hn' _ ht ht' => hp n hn hn'.le ht ht',?_⟩
  intro n hn hn'
  obtain ⟨Γ,I,hΓ,k,a,t,hoff,ht,h₁⟩ := hq' n hn hn'
  have hd' : 0 ≤ d₀ := (by norm_num : (0:ℝ) ≤ 160).trans ((le_max_right _ _).trans hd₀)
  exact ⟨Γ,I,hΓ,k,a,t,hoff,ht.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd' s.pos.le)) hσ.le),h₁⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
