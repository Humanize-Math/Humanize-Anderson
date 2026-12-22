import Critical.TangentDuoPlateRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateVacantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance plateVacantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateVacantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)

theorem large_radius (hle : 16 ≤ A) (hD : |D₀| ≤ A)
    {e : Ix × Ix} (he : e.1.1.1.val = k) (hb : sensorRadius s l < ((pairs₀) (j+1)).radius e.1) :
    s.grid.t (l+1) ≤ A^46 * rad k^2 := by
  have ha := s.pos
  have hc : (b.grid.cells e.1.1.1:ℝ)⁻¹ ≤ rad k := by
    refine le_trans (ceil_radius (x:=b.grid.atTime e.1.1.1)
      ((b.grid.interval _).2.trans (by nlinarith only [mul_pos q.beta s.pos]))).2 ?_
    rw [he];exact le_rfl
  have hw : Tangent.Radii.window A D₀ ≤ A^3 := by
    have hh : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
    have h₀ : D₀*Real.log A ≤ A*A :=
      mul_le_mul ((le_abs_self _).trans hD) (by linarith only [Real.log_le_sub_one_of_pos ha]) hh ha.le
    unfold Tangent.Radii.window
    linarith only [h₀,mul_le_mul_of_nonneg_right hle (sq_nonneg A)]
  change Real.sqrt _/A^20 < Tangent.Radii.window A D₀ / (b.grid.cells e.1.1.1:ℝ) at hb
  rw [div_eq_mul_inv (Tangent.Radii.window _ _)] at hb
  have hx := (div_lt_iff₀ (by positivity : 0 < A^20)).mp
    (hb.trans_le (mul_le_mul hw hc (by positivity) (by positivity)))
  have hy := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.le 2
  rw [Real.sq_sqrt (s.grid.pos _).le] at hy
  exact hy.trans_eq (by ring)

theorem open_bounds (hβ : β ≤ 1/100000000) (hA : 16 ≤ A) (hg : 20 ≤ Real.log A)
    (hθ : θ ≤ 1) (hθ₁ : 512 ≤ A^θ) (hk : k < b.grid.part.count) :
    (512 * rad k)^2 ≤ openTime ∧ openTime ≤ A^6 * rad k^2 := by
  have ha := s.pos
  have hp : 0 < rad k := Real.exp_pos _
  have hx := b.panel_bound hβ (k+1)
  have he : Real.exp (s.grid.logPoint ((front)+1))^2 = openTime := by
    rw [Mesh.logPoint,min_eq_left hx,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le]
  have hl := (le_div_iff₀ hp).mp (hθ₁.trans (b.grid.ratio hk).1)
  have hu := (div_le_iff₀ hp).mp (b.grid.ratio hk).2
  rw [←he]
  refine ⟨pow_le_pow_left₀ (by positivity)
    (hl.trans (Real.exp_le_exp.mpr (s.flat_shot b.grid (k+1)).arc.2)) _,?_⟩
  have hl₁ : Real.exp 1 ≤ A := (Real.le_log_iff_exp_le ha).mp (by linarith only [hg])
  have hu₁ : A^θ ≤ A := by
    convert Real.rpow_le_rpow_of_exponent_le (show 1 ≤ A by linarith) hθ using 1
    rw [Real.rpow_one]
  have ht := Real.exp_le_exp.mpr (fine_width hx (s.flat_shot b.grid (k+1)).arc)
  rw [Real.exp_add] at ht
  change _ ≤ rad (k+1) * _ at ht
  have ht' := ht.trans (mul_le_mul
    (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hl₁ hu₁ (by positivity) ha.le) hp.le)) hl₁ (Real.exp_pos _).le (by positivity))
  exact (pow_le_pow_left₀ (Real.exp_pos _).le ht' 2).trans_eq (by ring)

theorem before_distinct (hi : i+1 ≤ s.grid.k)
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

private theorem plate_avoid {J : ℕ} {t : Finset ℕ} (ht : t.card ≤ J)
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

def Distant (k l w₀ i : ℕ) : Prop :=
  b.recorded i ∧ i < (level) k ∧
  A^60*s.grid.t (i+1) ≤ s.grid.t (l+1) ∧
  A^74*s.grid.t (i+1) ≤ (rad k)^2 ∧
  (rad k)^2 ≤ A^w₀ * s.grid.t (i+1)

/-- The next macroscopic observation supplies a large enough ball for all
positions in the present cube, including the final complete interval. -/
theorem plate_options (hβ : β ≤ 1/100000000)
    (hj : j < b.grid.part.count) (hl : l ∈ b.faces j) (hk : k ≤ j)
    (hθ : θ ≤ 1/5000000000) (hθ₁ : 512 ≤ A^θ) (hg : 20 ≤ Real.log A)
    (hA : 16 ≤ A) (hn : 0 < n) (ho : (span)+46 ≤ o)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hD : |D₀| ≤ A) {e : Ix × Ix} (he : e.1.1.1.val = k)
    (hb : sensorRadius s l < ((pairs₀) (j+1)).radius e.1)
    (hafter : A^o*s.grid.t 0 < s.grid.t (l+1)) :
    ∃ pick : Fin (2*n+1) → ℕ, (∀ a, b.Distant k l o (pick a)) ∧
      ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
        ((level) (j+1)) n o A →
      ∀ x : UnitTorus, ∃ a : Fin (2*n+1),
        h.FrozenVacant z x (300*(A^2*rad k)) (s.grid.t (pick a+1)/8)
          (pick a) (before) := by
  have h₀ := b.large_radius hA hD he hb
  obtain ⟨hu,hv⟩ := b.open_bounds hβ hA hg (hθ.trans (by norm_num)) hθ₁ (hk.trans_lt hj)
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have hr : 0 < rad k := Real.exp_pos _
  have hu₁ : rad k^2 ≤ openTime := (pow_le_pow_left₀ hr.le
    (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 512)) 2).trans hu
  have hd : A^(span)*s.grid.t 0 ≤ openTime := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < A^46)
    rw [←mul_assoc,←pow_add,Nat.add_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ ho)
      (s.grid.pos 0).le).trans (hafter.le.trans (h₀.trans
        (mul_le_mul_of_nonneg_left hu₁ (by positivity))))
  have hfr := b.panel_bound hβ (k+1)
  obtain ⟨pick,hp,hs⟩ := b.recorded_slots hg hθ hfr hn hB hd
  refine ⟨pick,?_,?_⟩
  · intro a
    obtain ⟨hrec,hi,hg₁,hg₂⟩ := hp a
    have hi₀ := (Nat.succ_le_of_lt hi).trans hfr.le
    obtain ⟨h₁,h₂⟩ := b.before_distinct hi₀ hg₁ hv
    have h₃ : rad k^2 ≤ s.grid.t (l+1) := by
      have hh := (b.terminal_levels hk).trans (Finset.mem_Ico.mp hl).1
      have h₀ := Real.exp_le_exp.mpr ((s.flat_shot b.grid k).arc.2.trans
        (s.grid.logPoint_mono (Nat.succ_le_succ hh)))
      have ht : l+1 ≤ s.grid.k :=
        ((Finset.mem_Ico.mp hl).2.trans (b.panel_bound hβ (j+1)))
      rw [Mesh.logPoint,min_eq_left ht,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at h₀
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2).trans_eq (Real.sq_sqrt (s.grid.pos _).le)
    refine ⟨hrec,h₁,?_,h₂,?_⟩
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ (by decide : 60 ≤ (74:ℕ)))
        (s.grid.pos _).le).trans (h₂.trans h₃)
    exact hu₁.trans (hg₂.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha₁ (by omega)) (s.grid.pos _).le))
  intro z hc x
  obtain ⟨u,hu',hu''⟩ := hc (front) (b.terminal_levels (Nat.succ_le_succ hk)) hfr x
  obtain ⟨a,ha'⟩ := plate_avoid (show u.card ≤ 2*n by omega) pick hfr ha
    (fun m r hm => (hs m r hm).trans (le_mul_of_one_le_left (s.grid.pos _).le (by norm_num)))
  refine ⟨a,?_⟩
  intro l' hll he' y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hll
  have hh := h₂.trans_le (b.terminal_levels (Nat.le_succ k))
  have hg₁ : openTime ≤ A^o*s.grid.t (l'+1) := (hp a).2.2.2.trans
    (mul_le_mul (pow_le_pow_right₀ ha₁ (by omega))
      (s.grid.increasing (Nat.succ_le_succ h₁) (hh.trans hfr)) (s.grid.pos _).le (by positivity))
  have hg₂ : 512*rad k ≤ Real.sqrt (openTime) :=
    Real.le_sqrt_of_sq_le hu
  have hxy : dist y x ≤ (A^2+1)*Real.sqrt (openTime) := by
    have h₅ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hh.le) hfr)
    rw [add_mul,one_mul]
    linarith only [hy,h₅,Real.sqrt_nonneg (s.grid.t (l'+1)),
      mul_le_mul_of_nonneg_left hg₂ (sq_nonneg A),mul_nonneg (sq_nonneg A) hr.le]
  by_contra hne
  exact (not_lt.mpr (ha' l' (hu'' l' hh hg₁ y hxy hne) hh h₁)) he'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

