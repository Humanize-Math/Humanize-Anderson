import Critical.Extraction
import Mathlib.Tactic.Ring

/-! Section 3. Uniqueness up to translation, before using any centering rule. -/
noncomputable section
open Filter Topology
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X] (S : Scheme I K X)

/-- Output of the two comparison recursions. -/
def Rigidity : Prop :=
  ∀ ⦃p q μ ν⦄, S.Represents p μ → S.Represents q ν →
    ∃ v, Tendsto (S.delta p q) atTop (𝓝 v) ∧ (v = 0 → μ = ν)

/-- Consequence of the observable in E. Only used for injectivity. -/
def Identifies : Prop :=
  ∀ ⦃p q μ⦄, S.Represents p μ → S.Represents q μ →
    Tendsto (S.delta p q) atTop (𝓝 0)

structure Family (i : ℕ → I) (p : ℕ → K) (ν : ℝ → X) : Prop where
  terminal : Tendsto i atTop S.cutoff
  baseLaw : ∃ μ, S.Represents p μ
  realizes : ∀ m, S.Realizes p m (ν m)
  moving : ∀ (a : ℕ → ℝ) (m : ℝ), Tendsto a atTop (𝓝 m) →
    Tendsto (fun n => S.displaced (i n) (a n)) atTop (𝓝 (ν m))

omit [TopologicalSpace K] [MetricSpace X] in
theorem delta_add {p q r : ℕ → K} {v w : ℝ}
    (hv : Tendsto (S.delta p q) atTop (𝓝 v))
    (hw : Tendsto (S.delta q r) atTop (𝓝 w)) :
    Tendsto (S.delta p r) atTop (𝓝 (v + w)) := by
  convert hv.add hw using 1
  funext j
  unfold delta
  ring

omit [TopologicalSpace K] [MetricSpace X] in
theorem delta_sub {p q r : ℕ → K} {v w : ℝ}
    (hv : Tendsto (S.delta p q) atTop (𝓝 v))
    (hw : Tendsto (S.delta p r) atTop (𝓝 w)) :
    Tendsto (S.delta q r) atTop (𝓝 (w-v)) := by
  convert hw.sub hv using 1
  funext j
  unfold delta
  ring

theorem unique (hc : S.Rigidity) {p : ℕ → K} {m : ℝ} {μ ν : X}
    (hμ : S.Realizes p m μ) (hν : S.Realizes p m ν) : μ = ν := by
  obtain ⟨q,hq,h₁⟩ := hμ
  obtain ⟨r,hr,h₂⟩ := hν
  obtain ⟨v,hv,heq⟩ := hc hq hr
  exact heq ((tendsto_nhds_unique hv (S.delta_sub h₁ h₂)).trans (sub_self m))

theorem translate (hc : S.Rigidity) {i i' : ℕ → I} {p q : ℕ → K} {ν ν' : ℝ → X}
    (h : S.Family i p ν) (h' : S.Family i' q ν') :
    ∃ v, ∀ m, ν' m = ν (m + v) := by
  obtain ⟨_,hp⟩ := h.baseLaw
  obtain ⟨_,hq⟩ := h'.baseLaw
  obtain ⟨v,hv,_⟩ := hc hp hq
  refine ⟨v, fun m => S.unique hc ?_ (h.realizes (m + v))⟩
  obtain ⟨r,hr,hm⟩ := h'.realizes m
  exact ⟨r,hr,add_comm v m ▸ S.delta_add hv hm⟩

theorem family_injective (he : S.Identifies) {i : ℕ → I} {p : ℕ → K} {ν : ℝ → X}
    (h : S.Family i p ν) : Function.Injective ν := by
  intro m m' heq
  obtain ⟨q,hq,h₁⟩ := h.realizes m
  obtain ⟨r,hr,h₂⟩ := h.realizes m'
  rw [heq] at hq
  exact (sub_eq_zero.mp (tendsto_nhds_unique (S.delta_sub h₁ h₂) (he hq hr))).symm

variable [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

theorem family (h : S.Approximation) (hc : S.Rigidity) {i : ℕ → I} {p : ℕ → K}
    (hi : Tendsto i atTop S.cutoff)
    (hp : Tendsto (fun n => S.data (i n) 0) atTop (𝓝 p)) :
    ∃ ν, S.Family i p ν := by
  have hex (m : ℝ) : ∃ μ, S.Realizes p m μ := by
    obtain ⟨μ,hμ,_⟩ := S.extract h hi (tendsto_const_nhds (x := m)) hp
    exact ⟨μ,hμ⟩
  choose ν hν using hex
  obtain ⟨μ,hμ,_⟩ := S.law_limit h hi (tendsto_const_nhds (x := (0 : ℝ))) hp
  refine ⟨ν,hi,⟨μ,hμ⟩,hν,?_⟩
  intro a m ha
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨μ',hμ',φ,_,hφ⟩ := S.extract h (hi.comp hσ) (ha.comp hσ) (hp.comp hσ)
  rw [S.unique hc hμ' (hν m)] at hφ
  exact ⟨φ,hφ⟩

theorem subfamily (h : S.Approximation) (hc : S.Rigidity)
    {i : ℕ → I} (hi : Tendsto i atTop S.cutoff) :
    ∃ (σ : ℕ → ℕ) (p : ℕ → K) (ν : ℝ → X), StrictMono σ ∧ S.Family (i ∘ σ) p ν := by
  obtain ⟨p,σ,hσ,hp⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i n) 0)
  obtain ⟨ν,hν⟩ := S.family h hc (hi.comp hσ.tendsto_atTop) hp
  exact ⟨σ,p,ν,hσ,hν⟩

end Critical.Scheme
