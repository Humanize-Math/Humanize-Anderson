import Critical.MeanStep
import PaperAlignment.ShapeMeanCourse
import PaperAlignment.ShapeCellControl
import PaperAlignment.ShapePairCharge

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segStrictFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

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


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


open PointCut


def SegmentDuring (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (e : TailRange)
    (K : ℝ) (Test : Course (Space Ω) m → ℕ → ℝ → Prop) : Prop :=
  ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ j < a.r.k, ∀ x ∈ a.r.arc j,
    nearCap a P (A*(coupling a.i.strength a.i.ε)^2) (coupling a.i.strength a.i.ε) j x →
    priorSafe a P j → MeanUpTo a P j x K e → Test a j x

def SegmentCovariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (e : TailRange) : Prop :=
  ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧
    SegmentDuring W φ χ m L B J A e K (fun a i t => PairInput a P i t D)

theorem segment_strict (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (hm : m.Profiles) (hmv : MovingProbes m) (he : e.z ≤ 1)
    (h : SegmentCovariance W φ χ m L B J A e) :
    ∃ K : ℝ, 0 < K ∧ SegmentDuring W φ χ m L B J A e K (fun a i t => total a P i t ≤ goal a/4) := by
  obtain ⟨K,D,hK,hD,hpair⟩ := h
  obtain ⟨U,C,_,hC,hsm⟩ := segment_smooth W φ χ m L B J hm hmv he
  let M := capConstant A
  refine ⟨max K U,lt_max_of_lt_left hK,?_⟩
  unfold SegmentDuring at *
  filter_upwards [hpair,hsm,eventually_ge_atTop (1:ℝ),tiny_margins (2*C),
    tiny_margins (2*(M+factor C D M q.setup.loss.K))] with N hf hh hn hs hq
  intro t₀ ht₀ a ha hr j hj x hx hcap hp hu
  subst N
  have safe {l : ℕ} (hl : l ≤ j) : priorSafe a P l := fun i hi => hp _ (hi.trans_le hl)
  have hb : Bounds a P j x C D M := by
    constructor
    · intro l s h
      exact hh ht₀ a rfl hr l (h.1.trans_lt hj) s h.2.1 (safe h.1)
        ((restrict hu h.1 h.2.2).mono (le_max_right K U))
    · intro l s h
      have hh := facts hr hmv (h.1.trans_lt hj) (safe h.1) h.2.1
      exact ⟨(abs_nonneg _).trans hh.1.ge,cap_bound hr hmv (h.1.trans_lt hj) (safe h.1)
        h.2.1 (earlier hcap h.1 h.2.1 h.2.2)⟩
    · intro l s h
      exact hf ht₀ a rfl hr l (h.1.trans_lt hj) s h.2.1 (earlier hcap h.1 h.2.1 h.2.2)
        (safe h.1) ((restrict hu h.1 h.2.2).mono (le_max_left K U))
  exact hb.total_strict hx hn hC hD (cap_pos A).le q.setup.loss.pos.le (lifespan hr hj hp hx)
    hs hr.corridor hq (facts hr hmv hj hp hx).2


theorem segment_first_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ) (rates : Contact.Rates)
    (hm : m.Profiles) (hmv : MovingProbes m) (he : e.z ≤ 1)
    (h : SegmentCovariance W φ χ m L B J κ e) :
    SegmentFirstStep W φ χ m L B J κ rates e := by
  obtain ⟨K,hK,hs⟩ := segment_strict W φ χ m L B J _ hm hmv he h
  refine ⟨K,hK,?_⟩
  unfold SegmentDuring at hs
  filter_upwards [hs,segment_seed W φ χ m L B J hm,segment_post_cost W φ χ m (L+1) B hm,
    eventually_ge_atTop (1:ℝ),tiny_margins (2*1)] with N hu hi hd hn hq
  intro t₀ ht₀ a ha hr g A j hj x hx hc hp past hcur
  subst N
  have hg := goal_pos a
  have hold (i : ℕ) (hil : i < j) (s : ℝ) (hs : s ∈ a.r.arc i) :
      MeanBound a P i s g ∧ PeelPoints a P i s e.f e.z K e.c :=
    ⟨⟨(past.orders i hil s hs).first⟩,past.peel i hil s hs⟩
  have h₀ : total a P j (a.r.logPoint j) ≤ goal a := by
    cases j with
    | zero => exact (hi ht₀ a rfl hr).trans (by linarith only [hg])
    | succ i =>
      have hpre : MeanUpTo a P i (a.r.logPoint (i+1)) K e :=
        ⟨fun l hl => hold l (hl.trans (Nat.lt_succ_self _)),fun s hs _ => hold i
          (Nat.lt_succ_self _) s hs⟩
      have hh := hu ht₀ a rfl hr i hj _ (a.r.arc_right i)
        (earlier hc (Nat.le_succ _) (a.r.arc_right i) hx.1)
        (fun l hl => hp l (hl.trans (Nat.lt_succ_self _))) hpre
      exact (hd ht₀ a rfl hr.origin i hj hp).trans ((add_le_add hh (jump_size hr hn hq)).trans
        (by linarith only [hg]))
  rcases hj.eq_or_lt with rfl|hj
  · rw [a.r.last_arc,mem_singleton_iff] at hx
    subst x
    exact h₀
  refine on_arc hr hj hx hp h₀ ?_
  intro t ht ht'
  have hy : t ∈ a.r.arc j := ⟨ht.1,ht.2.trans hx.2⟩
  refine hu ht₀ a rfl hr j hj t hy (earlier hc le_rfl hy ht.2) hp ⟨hold,?_⟩
  intro s hs hst
  have hf := ht' s ⟨hs.1,hst⟩
  exact ⟨⟨hf⟩,hcur s hs (hst.trans ht.2) hf⟩

end MeanPath

end Critical.Shield.Method
