import Critical.TangentDuoPlateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnVacantPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance turnVacantPlateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnVacantPlateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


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

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) k
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)



def turnSites (n : ℕ) := 607^4*n

local notation "span" => 80+2+2*(4*turnSites n)
local notation "stop" => (level) (j+1)

theorem turnSites_ge (n : ℕ) : n ≤ turnSites n :=
  Nat.le_mul_of_pos_left _ (by norm_num : 0 < 607^4)

theorem turn_compact {F : ℕ → C(UnitTorus, ℝ)} {v : ℕ}
    (hc : Cloud.CompactPast s.grid F v n o A) :
    Cloud.CompactPast s.grid F v (turnSites n) o A := by
  intro j hj hj' x
  obtain ⟨t,ht,hu⟩ := hc j hj hj' x
  exact ⟨t,ht.trans (turnSites_ge _),hu⟩

/-- At the last observation there is no larger exposed face. Use finitely
many balls of the present radius to account for the whole support. -/
theorem turn_cover {F : ℕ → C(UnitTorus, ℝ)} {v : ℕ}
    (hc : Cloud.CompactPast s.grid F v n o A)
    (hj : j ≤ v) (hj' : j < s.grid.k) (x : UnitTorus)
    (hsmall : A^2*Real.sqrt (s.grid.t (j+1)) ≤ 1) :
    ∃ t : Finset ℕ, t.card ≤ turnSites n ∧
      ∀ l < j, s.grid.t (j+1) ≤ A^o*s.grid.t (l+1) →
      ∀ y, dist y x ≤ 301*(A^2*Real.sqrt (s.grid.t (j+1))) → F l y ≠ 0 → l ∈ t := by
  let r := A^2*Real.sqrt (s.grid.t (j+1))
  have hr : 0 < r := by have := s.grid.pos (j+1); have := s.pos; unfold r; positivity
  obtain ⟨w⟩ := Seed.cover (show 0 < 4*r/4 by positivity)
  obtain ⟨J,hJ,hj₀⟩ := cluster_count w (show 0 < 4*r by positivity)
    (by rw [show 4*r/4 = r by ring];exact hsmall) x
    (by norm_num : (0:ℝ) ≤ 301) id
  choose t ht hu using fun i => hc j hj hj' (w.center i)
  refine ⟨J.biUnion t,?_,?_⟩
  · have hJ' : J.card ≤ 607^4 := by
      exact_mod_cast hJ.trans_eq (by norm_num : (2*(301:ℝ)+5)^4 = 607^4)
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_card_nsmul _ _ n (fun i _ => ht i)).trans
      (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hJ')
  intro l hl hq y hy hy'
  refine Finset.mem_biUnion.mpr ⟨w.label y,hj₀ y ?_,hu _ l hl hq y ?_ hy'⟩
  · change _ ≤ 301*r at hy
    linarith only [hy]
  have hz : dist y (w.center (w.label y)) ≤ 4*r/4 := w.near _
  unfold r at hz
  linarith only [hz,Real.sqrt_nonneg (s.grid.t (j+1))]

theorem turn_open (hβ : β ≤ 1/100000000) (hA : 16 ≤ A)
    (hg : 20 ≤ Real.log A) :
    rad k^2 ≤ openTime ∧ openTime ≤ A^6*rad k^2 := by
  have ha := s.pos
  have hx := b.panel_bound hβ k
  have he : Real.exp (s.grid.logPoint ((front)+1))^2 = openTime := by
    rw [Mesh.logPoint,min_eq_left hx,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le]
  rw [←he]
  refine ⟨pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (s.flat_shot b.grid k).arc.2) _,?_⟩
  have hl₁ : Real.exp 1 ≤ A := (Real.le_log_iff_exp_le ha).mp (by linarith only [hg])
  have ht := Real.exp_le_exp.mpr (fine_width hx (s.flat_shot b.grid k).arc)
  rw [Real.exp_add] at ht
  change _ ≤ rad k * _ at ht
  have hh : Real.exp 1 ≤ A^3 := hl₁.trans (le_self_pow₀ (by linarith) (by decide))
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (ht.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)) 2).trans_eq (by ring)

theorem turn_half (hl : l+1 = stop) (hk : k ≤ j+1) :
    rad k^2 ≤ 2*s.grid.t (l+1) := by
  have hp := (s.grid.onArc (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).after
  have hh := hp.trans (mul_le_mul_of_nonneg_right
    (show 1 + 10 * q.setup.δ / 2 ≤ 2 by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)
  rw [hl]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (s.grid.increasing
    (b.terminal_levels hk) (s.flat_shot b.grid (j+1)).bound) (by norm_num)))
  change rad k^2 ≤ RealAxis.HeatSymbol.time (-(b.grid.atTime k))
  rw [RealAxis.HeatSymbol.time,neg_neg]
  exact le_rfl

theorem turn_before (hi : b.Distant k l o i) : i < l := by
  by_contra! hli
  have ht := s.grid.increasing (Nat.succ_le_succ hli)
    (show i+1 ≤ s.grid.k from hi.2.1.trans_le (s.flat_shot b.grid k).bound)
  exact (not_lt.mpr (hi.2.2.1.trans ht)) (lt_mul_of_one_lt_left (s.grid.pos _) (one_lt_pow₀
    (by linarith only [s.large] : 1 < A) (by decide : (60:ℕ) ≠ 0)))

theorem turn_separation (hi : i+1 ≤ s.grid.k)
    (hgap : A^80*s.grid.t (i+1) ≤ openTime)
    (hb : openTime ≤ A^6 * rad k^2) :
    i < (before) ∧ A^74*s.grid.t (i+1) ≤ rad k^2 := by
  have ha := s.pos
  have hu : A^74*s.grid.t (i+1) ≤ rad k^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < A^6)
    rw [←mul_assoc,←pow_add]
    exact hgap.trans hb
  refine ⟨?_,hu⟩
  by_contra! h
  have hh : rad k^2 ≤ s.grid.t (i+1) := by
    have h₀ := Real.exp_le_exp.mpr ((s.flat_shot b.grid k).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ h)))
    rw [Mesh.logPoint,min_eq_left hi,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at h₀
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2).trans_eq (Real.sq_sqrt (s.grid.pos _).le)
  exact not_lt.mpr (hu.trans hh) (lt_mul_of_one_lt_left (s.grid.pos _) (one_lt_pow₀ (by linarith only [s.large])
    (by decide : (74:ℕ) ≠ 0)))

private theorem turn_avoid {J : ℕ} {t : Finset ℕ} (ht : t.card ≤ J)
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

theorem turn_options (hβ : β ≤ 1/100000000)
    (hlend : l+1 = stop) (hk : k ≤ j+1)
    (hθ : θ ≤ 1/5000000000) (hg : 20 ≤ Real.log A)
    (hA : 16 ≤ A) (hn : 0 < n) (ho : (span)+46 ≤ o)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hafter : A^o*s.grid.t 0 < s.grid.t (l+1))
    (hsmall : A^5*Real.exp (-β*A) ≤ 1)
    (h₀ : s.grid.t (l+1) ≤ A^46 * rad k^2) :
    ∃ pick : Fin (2*turnSites n+1) → ℕ, (∀ a, b.Distant k l o (pick a)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
        ((level) (j+1)) n o A →
      ∀ x : UnitTorus, ∃ a : Fin (2*turnSites n+1),
        h.FrozenVacant z x (300*(A^2*rad k)) (s.grid.t (pick a+1)/8)
          (pick a) (before) := by
  obtain ⟨hu₁,hv⟩ := b.turn_open (k:=k) hβ hA hg
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have hr : 0 < rad k := Real.exp_pos _
  have hd : A^(span)*s.grid.t 0 ≤ openTime := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < A^46)
    rw [←mul_assoc,←pow_add,Nat.add_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ ho)
      (s.grid.pos 0).le).trans (hafter.le.trans (h₀.trans
        (mul_le_mul_of_nonneg_left hu₁ (by positivity))))
  have hfr := b.panel_bound hβ k
  obtain ⟨pick,hp,hs⟩ := b.recorded_slots hg hθ hfr (hn.trans_le (turnSites_ge n)) hB hd
  refine ⟨pick,?_,?_⟩
  · intro a
    obtain ⟨hrec,hi,hg₁,hg₂⟩ := hp a
    have hi₀ := (Nat.succ_le_of_lt hi).trans hfr.le
    obtain ⟨h₁,h₂⟩ := b.turn_separation hi₀ hg₁ hv
    have h₃ := b.turn_half hlend hk
    refine ⟨hrec,h₁,?_,h₂,?_⟩
    · have h₄ : 2*A^60 ≤ A^74 := by
        rw [show A^74=A^14*A^60 by ring]
        exact mul_le_mul_of_nonneg_right ((by linarith only [hA] : (2:ℝ) ≤ A).trans
          (le_self_pow₀ ha₁ (by decide))) (by positivity)
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (s.grid.pos (pick a+1)).le]
    exact hu₁.trans (hg₂.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha₁ (by omega)) (s.grid.pos _).le))
  intro z hc x
  have hsmall' : A^2*Real.sqrt openTime ≤ 1 := by
    have hu : Real.sqrt openTime ≤ A^3*rad k :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hv.trans_eq (by ring)⟩
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg A)).trans ?_
    rw [←mul_assoc,←pow_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (b.grid.interval k).2)
      (by positivity : 0 ≤ A^(2+3))).trans hsmall
  obtain ⟨u,hu',hu''⟩ := turn_cover hc (b.terminal_levels hk) hfr x hsmall'
  obtain ⟨a,ha'⟩ := turn_avoid (show u.card ≤ 2*turnSites n by omega) pick hfr ha
    (fun m r hm => (hs m r hm).trans (le_mul_of_one_le_left (s.grid.pos _).le (by norm_num)))
  refine ⟨a,?_⟩
  intro l' hll he' y hy
  obtain ⟨h₁,hh⟩ := Finset.mem_Ico.mp hll
  have hg₁ : openTime ≤ A^o*s.grid.t (l'+1) := (hp a).2.2.2.trans
    (mul_le_mul (pow_le_pow_right₀ ha₁ (by omega))
      (s.grid.increasing (Nat.succ_le_succ h₁) (hh.trans hfr)) (s.grid.pos _).le (by positivity))
  have hg₂ : rad k ≤ Real.sqrt openTime := Real.le_sqrt_of_sq_le hu₁
  have hxy : dist y x ≤ 301*(A^2*Real.sqrt openTime) := by
    have h₅ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hh.le) hfr)
    linarith only [hy,h₅,Real.sqrt_nonneg openTime,
      mul_le_mul_of_nonneg_left hg₂ (sq_nonneg A),
      le_mul_of_one_le_left (Real.sqrt_nonneg openTime) (one_le_pow₀ (n:=2) ha₁)]
  by_contra hne
  exact (not_lt.mpr (ha' l' (hu'' l' hh hg₁ y hxy hne) hh h₁)) he'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
