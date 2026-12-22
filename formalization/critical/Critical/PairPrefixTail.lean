import Critical.PairPrefixNear
import Critical.PairPrefixSurface

/-! Move the unweighted pair from the initial or retained surface to
any point of the pre-decision scan, at a uniform cost in the coupling. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

theorem pair_tail_cost (hA : 0 ≤ A) : ∀ᶠ N in atTop, ∀ {i}, Record.Corridor N i →
    ∀ {j : ℕ} {y x : ℝ}, (j:ℝ) ≤ A*N → y-x ≤ 21*Real.log N →
      2*tiny N^760*(y-x)+j*tiny N^1800 ≤ 2*(coupling i.strength i.ε)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),PairHeat.log_cost,tiny_margins A]
    with N hn hl hv
  intro i hi j y x hj hx
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have hm := tiny_small hn
  have h₁ : 2*tiny N^760*(y-x) ≤ 3/2*N⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*tiny N^760)).trans ?_
    have he := (pow_le_pow_of_le_one ht.le hm (by decide : (512:ℕ) ≤ 752)).trans_eq (tiny_512 hp)
    rw [show (760:ℕ) = 752+8 from rfl,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 752),he,inv_nonneg.mpr hp.le]
  have h₂ : (j:ℝ)*tiny N^1800 ≤ N⁻¹/2 := by
    refine (mul_le_mul hj (pow_le_pow_of_le_one ht.le hm (by decide : (513+512:ℕ) ≤ 1800))
      (by positivity) (by positivity)).trans ?_
    rw [pow_add _ 513,pow_succ _ 512,tiny_512 hp]
    have he := mul_inv_cancel₀ hp.ne'
    linarith only [mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hp.le),
      congrArg (fun z => A*z*(N⁻¹*tiny N)) he]
  linarith only [h₁,h₂,inv_le_pair hi]

def pairBudget (β C : ℝ) := max C (scalarCeiling β+1)+2

theorem reach_pair (ho : b.p.Origin W φ L B) (_hi : Record.Corridor b.p.i.length b.p.i)
    (hy : y ∈ b.p.r.arc b.j)
    (h : (full b).Advance (tiny b.p.i.length^760) (tiny b.p.i.length^1800) y)
    (he : ∀ {j : ℕ} {y x : ℝ}, (j:ℝ) ≤ q.setup.loss.K*b.p.i.length →
      y-x ≤ 21*Real.log b.p.i.length →
      2*tiny b.p.i.length^760*(y-x)+j*tiny b.p.i.length^1800 ≤
        2*(coupling b.p.i.strength b.p.i.ε)^2)
    (hx : x ∈ Icc ((full b).logRadius i) ((full b).logRadius (i+1)))
    (hj : i ≤ b.j) (hxy : x ≤ y) (ht : y-x ≤ 21*Real.log b.p.i.length)
    (hb : loadAt μ₀ ((full b).field i x) 2 x ≤ D*(coupling b.p.i.strength b.p.i.ε)^2) :
    loadAt μ₀ (courseField b.p b.j y) 2 y ≤ (D+2)*(coupling b.p.i.strength b.p.i.ε)^2 := by
  have hn : (b.j:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr b.inside.le).trans (b.p.r.count.trans
      (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  have hy' := full_arc le_rfl hy
  rw [track_field (full b) ho (j := b.j) le_rfl hy',add_mul]
  refine (h.interval ho hj le_rfl hx hy' hxy le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add hb (he hn ht)

theorem reach_cases {C : ℝ} (ho : b.p.Origin W φ L B)
    (hi : Record.Corridor b.p.i.length b.p.i) (hn : 2 ≤ b.p.i.length)
    (hy : y ∈ b.p.r.arc b.j)
    (h : (full b).Advance (tiny b.p.i.length^760) (tiny b.p.i.length^1800) y)
    (he : ∀ {j : ℕ} {y x : ℝ}, (j:ℝ) ≤ q.setup.loss.K*b.p.i.length →
      y-x ≤ 21*Real.log b.p.i.length →
      2*tiny b.p.i.length^760*(y-x)+j*tiny b.p.i.length^1800 ≤
        2*(coupling b.p.i.strength b.p.i.ε)^2)
    (hs : loadAt μ₀ ((full b).field 0 (start b)) 2 (start b) ≤ C*(coupling b.p.i.strength b.p.i.ε)^2)
    (hr : ∀ r : b.Retained, Real.log b.p.i.length ≤ r.logRadius (r.k+1)-r.logRadius 0 →
      loadAt μ₀ (courseField b.p r.k (cutPoint b)) 2 (cutPoint b) ≤
        (scalarCeiling β+1)/b.p.i.length) :
    loadAt μ₀ (courseField b.p b.j y) 2 y ≤ pairBudget β C*(coupling b.p.i.strength b.p.i.ε)^2 := by
  rcases cut_dichotomy ho.regular with h₀|⟨r,h₀⟩
  · have hh : start b = b.p.r.logPoint 0 := by
      rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
      rfl
    refine reach_pair ho hi hy h he (start_region b) (Nat.zero_le _)
      (hh.le.trans ((b.p.r.logPoint_mono (Nat.zero_le _)).trans hy.1)) ?_
      (hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    rw [hh]
    exact (sub_le_sub_right hy.2 _).trans h₀
  · have hx : cutPoint b ∈ Icc ((full b).logRadius r.k) ((full b).logRadius (r.k+1)) :=
      retained_arc r le_rfl (by rw [show cutPoint b = _ from r.log_last.symm]; exact right_mem_Icc.mpr (r.ordered _ le_rfl))
    have ht := hr r h₀
    rw [track_field (full b) ho r.prior hx] at ht
    refine reach_pair ho hi hy h he hx r.prior ((cut_before hn).trans hy.1) ?_ ?_
    · linarith only [hy.2,cut_length b,Real.log_nonneg ho.regular.large.le]
    · have hβ := q.setup.beta
      rw [div_eq_mul_inv] at ht
      exact ht.trans (mul_le_mul (le_max_right _ _) (inv_le_pair hi)
        (by positivity) (le_max_of_le_right (by unfold scalarCeiling; positivity)))

end Critical.Shield.Method
