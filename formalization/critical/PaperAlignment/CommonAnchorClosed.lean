import PaperAlignment.CommonAnchorPath

/-! Endpoint passage of scalar response estimates at every admissible measurement. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorClosedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shield.Spatial (measuredResponse)
set_option maxHeartbeats 1300000

theorem rolling_anchor (s : Gauge W φ m B N) (hM : M = (⌊N⌋₊:ℝ)+1)
    (hb : ∀ l ≥ N, AnchorPrices W φ m B J A l) (hx : Trajectory.Body.Safe β J M x)
    (ht : t ≤ -β*M) (hi : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A) :
    AnchorRMS P (s.rolling M x) i t M := by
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
  choose Y hY using fun n => rolling_on s (hs _ (hr' n).1.1) (hlo _ (hr' n).1.1)
    (hhi _ (hr' n).1.1) (h₃ n)
  have hd' : D.Countable := (Set.countable_range r).insert M
  have hM' : M ∈ D := mem_insert _ _
  have hf' := hf.mono hd
  have hlow (l) (h : l ∈ D) := hlo l (hd h)
  have hhi' (l) (h : l ∈ D) := hhi l (hd h)
  have hs' (l) (h : l ∈ D) := hs l (hd h)
  have hlim : Tendsto r atTop (𝓝[D] M) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩
  intro y hy p τ hτ hτ' hτ''
  have hf₀ (n : ℕ) : (Y n).a = y.a :=
    (hY n).symbol.trans ((KernelPath.symbol_approach (s := s)
      (hlow _ (hr₀ n)) hn.le hx (hs' _ (hr₀ n))).trans hy.symbol.symm)
  have ht₀ (n : ℕ) : (Y n).s = y.s := neg_injective ((hY n).time.trans hy.time.symm)
  refine GoodRMS.limit (v := fun n => measuredResponse (p.move (hf₀ n)))
    (hr.mono_right nhdsWithin_le_nhds) ?_ (fun n => h₄ n (Y n) (hY n)
      (p.move (hf₀ n)) τ hτ hτ' hτ'')
  filter_upwards [s.rolling_phases id f continuousOn_id hf' hlow hhi' hs' hd' hi.bound] with w hw
  refine p.response_limit w Y hf₀ ht₀ ?_
  have h₅ := (hw _ hM').tendsto.comp hlim
  change Tendsto (fun n => ((s.rolling (r n) (f (r n))).pre i).V w) atTop
    (𝓝 (((s.rolling M (f M)).pre i).V w)) at h₅
  rw [he] at h₅
  have hh (n : ℕ) := (hY n).phase
  simp only [hh,hy.phase]
  exact h₅

theorem StripChoice.anchor (h : StripChoice W φ m B M x a)
    (hb : ∀ l ≥ M-1, AnchorPrices W φ m B J A l)
    (hx : Trajectory.Body.Safe β J M x) (ht : t ≤ -β*M)
    (hi : Face a t i) (hc : StrictPrefix a P i t A)
    (hy : Solution a i t y) (p : Reference y) :
    Chargeable (supply P) (measuredResponse p) a.τ (4/β) β M := by
  refine .inr ⟨p.response_bound hy,?_⟩
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · exact (hb M (by linarith only)).2 s x i t hx hi hc y hy p
  have hh : M-1 ≤ N := by linarith only [he,Nat.floor_le s.pos.le]
  exact rolling_anchor s he (fun l h => hb l (hh.trans h)) hx ht hi hc y hy p

end Critical.Shield.Reset
