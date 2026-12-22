import Critical.ResetSelection
import Critical.RollingSwitch

/-! Stay strictly to the left of an integer and keep the whole cap
through the observation time. The larger cap leaves room for perturbation. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Topology
variable {R : ℝ}

structure LeftApproach (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N M : ℝ)
    (s : Gauge W φ m B N) (x : Trajectory.Body) (t : ℝ) where
  D : Set ℝ
  f : ℝ → Trajectory.Body
  atEnd : f M = x
  countable : D.Countable
  last : M ∈ D
  cont : ContinuousOn f D
  lower : ∀ l ∈ D, N ≤ l
  upper : ∀ l ∈ D, l ≤ (⌊N⌋₊:ℝ)+1
  safe : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l)
  r : ℕ → ℝ
  tend : Tendsto r atTop (𝓝[D] M)
  inside : ∀ n, r n ∈ D
  before : ∀ n, r n < M
  strip : ∀ n, ⌊r n⌋₊ = ⌊N⌋₊
  cap : ∀ n, Through (s.rolling (r n) (f (r n))) P t (2*R)

theorem left_approach (s : Gauge W φ m B N) (hM : M = (⌊N⌋₊:ℝ)+1)
    (hx : Trajectory.Body.Safe β J M x) (hR : 0 < R)
    (hc : PrefixCap (s.rolling M x) P s.grid.k t R) :
    Nonempty (LeftApproach W φ m B J R N M s x t) := by
  have hn : N < M := (Nat.lt_floor_add_one N).trans_eq hM.symm
  have hm := s.pos.trans hn
  let f := approach x M
  let T := Slice β J N M x
  have he : f M = x := arrive x hm
  obtain ⟨hl,hu⟩ := neighborhood hx s.pos hn
  have hf : ContinuousOn f T := (approach_cont x M s.pos).mono
    (fun _ hl => hl.1.1)
  have hlo (l) (h : l ∈ T) : N ≤ l := h.1.1
  have hhi (l) (h : l ∈ T) : l ≤ (⌊N⌋₊:ℝ)+1 := h.1.2.trans_eq hM
  have hs (l) (h : l ∈ T) : Trajectory.Body.Safe β J l (f l) := h.2
  have hh : ∀ᶠ l in 𝓝[<] M, l ∈ T ∧ l < M :=
    (Eventually.filter_mono hu self_mem_nhdsWithin).and self_mem_nhdsWithin
  have hc' : StrictPrefix (s.rolling M (f M)) P s.grid.k t (5*(2*R)) := by
    rw [he]
    exact hc.strict hR (by linarith only [hR])
  have hv := hh.and ((strict_neighborhood s hf hlo hhi hs hl le_rfl hc').filter_mono hu)
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently hv.frequently
  let D := Insert.insert M (Set.range r)
  have hd : D ⊆ T := by
    rintro l (h|⟨n,rfl⟩)
    · exact h.symm ▸ hl
    exact (hr' n).1.1
  have hr₀ n : r n ∈ D := mem_insert_of_mem _ (mem_range_self n)
  have h₁ n : ⌊r n⌋₊ = ⌊N⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono (hlo _ (hr' n).1.1))
    have hh := (Nat.floor_le (s.pos.le.trans (hlo _ (hr' n).1.1))).trans_lt
      ((hr' n).1.2.trans_eq hM)
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  refine ⟨⟨D,f,he,(Set.countable_range r).insert M,mem_insert _ _,hf.mono hd,
    fun l h => hlo l (hd h),fun l h => hhi l (hd h),fun l h => hs l (hd h),r,
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩,hr₀,
    fun n => (hr' n).1.2,h₁,?_⟩⟩
  intro n j hj u ha ht
  exact ((hr' n).2 j hj u ha ht).le

end Critical.Shield.Reset
