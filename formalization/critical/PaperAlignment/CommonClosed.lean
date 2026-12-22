import PaperAlignment.CommonPath

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open Topology
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {D₀ : Set ℝ} {f : ℝ → Trajectory.Body}
  {s : Gauge W φ m B N}

open MatrixSmoothing
set_option maxHeartbeats 1300000

theorem rolling_prices (s : Gauge W φ m B N) (hM : M = (⌊N⌋₊:ℝ)+1)
    (hb : ∀ l ≥ N, ActualPrices W φ m B J A hσ hu l) (hx : Trajectory.Body.Safe β J M x)
    (ht : t ≤ -β*M) (hi : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A) :
    ∃ y, PricedEntry W (s.rolling M x) i ⌊N⌋₊ M t y hσ hu := by
  have hn : N < M := (Nat.lt_floor_add_one N).trans_eq hM.symm
  have hm := s.pos.trans hn
  let f := approach x M
  let T := Slice β J N M x
  have he : f M = x := arrive x hm
  obtain ⟨hl,hU⟩ := neighborhood hx s.pos hn
  have hf : ContinuousOn f T := (approach_cont x M s.pos).mono
    (fun _ hl => hl.1.1)
  have hlo (l) (h : l ∈ T) : N ≤ l := h.1.1
  have hhi (l) (h : l ∈ T) : l ≤ (⌊N⌋₊:ℝ)+1 := h.1.2.trans_eq hM
  have hs (l) (h : l ∈ T) : Trajectory.Body.Safe β J l (f l) := h.2
  have hv : ∀ᶠ l in 𝓝[<] M,
      (l ∈ T ∧ l < M) ∧ StrictPrefix (s.rolling l (f l)) P i t A := by
    have hh : ∀ᶠ l in 𝓝[<] M, l ∈ T ∧ l < M :=
      (Eventually.filter_mono hU self_mem_nhdsWithin).and self_mem_nhdsWithin
    have h' : StrictPrefix (s.rolling M (f M)) P i t A := by rw [he]; exact hc
    exact hh.and ((strict_neighborhood s hf hlo hhi hs hl hi.bound h').filter_mono hU)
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
  have h₂ n : t < -β*r n := ht.trans_lt (mul_lt_mul_of_neg_left
    (hr' n).1.2 (neg_neg_of_pos q.beta))
  have h₃ n : Face (s.rolling (r n) (f (r n))) t i := ⟨hi.bound,hi.inside⟩
  have h₄ n := (hb _ (hlo _ (hr' n).1.1)).interior s (hs _ (hr' n).1.1)
    (hlo _ (hr' n).1.1) (h₁ n) (h₂ n) (h₃ n) (hr' n).2
  choose Y hY using h₄
  have hd' : D.Countable := (Set.countable_range r).insert M
  have hM' : M ∈ D := mem_insert _ _
  have hf' := hf.mono hd
  have hlow (l) (h : l ∈ D) := hlo l (hd h)
  have hhi' (l) (h : l ∈ D) := hhi l (hd h)
  have hs' (l) (h : l ∈ D) := hs l (hd h)
  have hlim : Tendsto r atTop (𝓝[D] M) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩
  obtain ⟨y,hy⟩ := rolling_on s hx hn.le hM.le hi
  have hstrip : StripChoice W φ m B M x (s.rolling M x) := .inr ⟨N,s,hM,rfl⟩
  refine ⟨y,rolling_schedule s x hn.le hM.le,hi,hy,hstrip.prepared hx hi hy,?_,?_⟩
  · intro j hj a
    have hj' : j < s.grid.k := hj.trans_le hi.bound
    have hh := ((point_moving s hf' hlow hhi' hs' hd' hj' a) M hM').tendsto.comp hlim
    rw [he] at hh
    exact le_of_tendsto hh (.of_forall fun n => (hY n).points j hj a)
  intro x₀ τ hτ hτ' hτ''
  obtain ⟨U,hU',hv⟩ := KernelPath.rotating_inverse s hf' hlow hhi' hs' hd' hi.bound hi.inside
  let L := legSource y.a hσ hu y.positive x₀
  refine GoodRMS.limit (v := fun n => Shield.Spatial.heatResponse (Y n) hσ hu x₀)
    (hr.mono_right nhdsWithin_le_nhds) ?_ (fun n => (hY n).rms x₀ τ hτ hτ' hτ'')
  have hf₀ (n : ℕ) : (Y n).a = y.a :=
    (hY n).solution.symbol.trans ((KernelPath.symbol_approach (s := s)
      (hlow _ (hr₀ n)) hn.le hx (hs' _ (hr₀ n))).trans hy.symbol.symm)
  have hL (n : ℕ) : legSource (Y n).a hσ hu (Y n).positive x₀ = L := by
    have ht : (Y n).s = y.s := neg_injective ((hY n).solution.time.trans hy.time.symm)
    have h₀ : (Y n).S = y.S := by rw [Contact.S,Contact.S,ht]
    have h' (s v : ℝ) (hs : 0 < s) (hv : 0 < v) (he : s = v) :
        legSource (Y n).a hσ hu hs x₀ = legSource y.a hσ hu hv x₀ := by
      subst v; rw [hf₀ n]
    exact h' _ _ _ _ h₀
  filter_upwards [hv] with w hw
  have h₅ : U M = y.G := hU' _ hM' y (by rw [he]; exact hy)
  have h₆ (n : ℕ) : U (r n) = (Y n).G := hU' _ (hr₀ n) (Y n) (hY n).solution
  have h₇ := (ContinuousLinearMap.apply ℂ UnitTorusL2 L).continuous.continuousAt.tendsto.comp
    ((hw _ hM').tendsto.comp hlim)
  change Tendsto (fun n => U (r n) w L) atTop (𝓝 (U M w L)) at h₇
  simp only [Shield.Spatial.heatResponse,hL]
  simp only [h₆,h₅] at h₇
  exact h₇

end Critical.Shield.Reset
