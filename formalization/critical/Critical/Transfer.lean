import Critical.Families
import Critical.CenterTail

/-! Section 3, last steps. The score is the expectation of the bounded
detector in H⁻⁹⁴. Its convergence to zero is a criterion for escape. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (S : Scheme I K X) (D : X → ℝ)

def reference (i : I) := center (D ∘ S.law i)
def location (i : I) (c : ℝ) := (c - S.reference D i) / S.width i
def offset (i : I) := (S.reference D i - S.base i) / S.width i

structure Detection : Prop where
  continuous : Continuous D
  finite : ∀ i, Continuous (D ∘ S.law i) ∧ ∀ x, D (S.law i x) ∈ Set.Ioc (0:ℝ) 1
  positive : ∀ ⦃p μ⦄, S.Represents p μ → 0 < D μ
  escape : ∀ (i : ℕ → I) (a : ℕ → ℝ), Tendsto i atTop S.cutoff →
    Tendsto (fun n => |a n|) atTop atTop →
    Tendsto (fun n => D (S.displaced (i n) (a n))) atTop (𝓝 0)

/-- Center the entire family, including the origin of the parameter. -/
def recenter (D : X → ℝ) (ν : ℝ → X) (m : ℝ) := ν (m + center (D ∘ ν))

def ValidCenter (i : I) : Prop :=
  let w := weight (D ∘ S.law i)
  Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x

/-- Continuity at each cutoff suffices. Escape supplies the common
bounded support of the half-height weights along each extracted family. -/
theorem offset_and_valid (hd : S.Detection D) {i : ℕ → I} {p : ℕ → K} {ν : ℝ → X}
    (h : S.Family i p ν) :
    Profile (D ∘ ν) ∧ Tendsto (S.offset D ∘ i) atTop (𝓝 (center (D ∘ ν))) ∧
      ∀ᶠ n in atTop, S.ValidCenter D (i n) := by
  refine center_moving_bounded (F := fun n => D ∘ S.law (i n)) (P := D ∘ ν)
    (b := S.base ∘ i) (s := S.width ∘ i) (fun n => S.width_pos (i n))
    (fun n => (hd.finite (i n)).1) (fun n x => ((hd.finite (i n)).2 x).1)
    (fun n x => ((hd.finite (i n)).2 x).2) ?_ ?_ (fun a ha => hd.escape i a h.terminal ha)
  · intro x
    obtain ⟨_,hμ,_⟩ := h.realizes x
    exact hd.positive hμ
  · intro a m ha
    exact hd.continuous.continuousAt.tendsto.comp (h.moving a m ha)

theorem offset_limit (hd : S.Detection D) {i : ℕ → I} {p : ℕ → K} {ν : ℝ → X}
    (h : S.Family i p ν) :
    Profile (D ∘ ν) ∧ Tendsto (S.offset D ∘ i) atTop (𝓝 (center (D ∘ ν))) :=
  ⟨(S.offset_and_valid D hd h).1, (S.offset_and_valid D hd h).2.1⟩

theorem eventually_valid [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    [S.cutoff.IsCountablyGenerated] (ha : S.Approximation) (hc : S.Rigidity)
    (hd : S.Detection D) : ∀ᶠ i in S.cutoff, S.ValidCenter D i := by
  by_contra hn
  obtain ⟨i,hi,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨σ,p,ν,_,hf⟩ := S.subfamily ha hc hi
  obtain ⟨n,hg⟩ := (S.offset_and_valid D hd hf).2.2.exists
  exact hbad (σ n) hg

theorem centered_equal (hd : S.Detection D) (hc : S.Rigidity)
    {i i' : ℕ → I} {p q : ℕ → K} {ν ν' : ℝ → X}
    (h : S.Family i p ν) (h' : S.Family i' q ν') :
    recenter D ν' = recenter D ν := by
  obtain ⟨v,hv⟩ := S.translate hc h h'
  have hP : D ∘ ν' = fun m => (D ∘ ν) (v + 1 * m) := by
    funext m
    simp only [Function.comp_apply, hv, one_mul, add_comm v m]
  have hb : center (D ∘ ν') = center (D ∘ ν) - v := by
    rw [hP, center_affine (S.offset_limit D hd h).1 v zero_lt_one, div_one]
  funext m
  unfold recenter
  rw [hb, hv, add_assoc, sub_add_cancel]

omit [TopologicalSpace K] [MetricSpace X] in
theorem mass_identity (i : I) (c : ℝ) :
    S.displaced i (S.location D i c + S.offset D i) = S.law i c := by
  unfold displaced location offset
  have hw := (S.width_pos i).ne'
  congr 1
  field_simp

theorem centered_limit (hd : S.Detection D) {i : ℕ → I} {p : ℕ → K} {ν : ℝ → X}
    (h : S.Family i p ν) {c : ℕ → ℝ} {m : ℝ}
    (hm : Tendsto (fun n => S.location D (i n) (c n)) atTop (𝓝 m)) :
    Tendsto (fun n => S.law (i n) (c n)) atTop (𝓝 (recenter D ν m)) := by
  have hl := h.moving _ _ (hm.add (S.offset_limit D hd h).2)
  simpa only [Function.comp_apply, S.mass_identity, recenter] using hl

theorem centered_escape (hd : S.Detection D) {i : ℕ → I} {p : ℕ → K} {ν : ℝ → X}
    (h : S.Family i p ν) {c : ℕ → ℝ}
    (hm : Tendsto (fun n => |S.location D (i n) (c n)|) atTop atTop) :
    Tendsto (fun n => D (S.law (i n) (c n))) atTop (𝓝 0) := by
  let a := fun n => S.location D (i n) (c n) + S.offset D (i n)
  have ha : Tendsto (fun n => |a n|) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hm.atTop_add (S.offset_limit D hd h).2.abs.neg)
    filter_upwards with n
    dsimp [a]
    rw [← sub_eq_add_neg]
    simpa only [sub_neg_eq_add, abs_neg] using
      abs_sub_abs_le_abs_sub (S.location D (i n) (c n)) (-S.offset D (i n))
  simpa only [a, S.mass_identity] using hd.escape i a h.terminal ha

/-- All terminal sequences share the same family. The final index can
vary through a continuum, with arbitrary coupling errors tending to zero. -/
structure Limit (ν : ℝ → X) : Prop where
  convergence : ∀ (i : ℕ → I) (c : ℕ → ℝ) (m : ℝ), Tendsto i atTop S.cutoff →
    Tendsto (fun n => S.location D (i n) (c n)) atTop (𝓝 m) →
    Tendsto (fun n => S.law (i n) (c n)) atTop (𝓝 (ν m))
  escape : ∀ (i : ℕ → I) (c : ℕ → ℝ), Tendsto i atTop S.cutoff →
    Tendsto (fun n => |S.location D (i n) (c n)|) atTop atTop →
    Tendsto (fun n => D (S.law (i n) (c n))) atTop (𝓝 0)
  represented : ∀ m, ∃ p, S.Represents p (ν m)
  injective : S.Identifies → Function.Injective ν

theorem full_limit {ν : ℝ → X} (h : S.Limit D ν)
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {i : J → I} {c : J → ℝ} {m : ℝ} (hi : Tendsto i l S.cutoff)
    (hm : Tendsto (fun j => S.location D (i j) (c j)) l (𝓝 m)) :
    Tendsto (fun j => S.law (i j) (c j)) l (𝓝 (ν m)) :=
  tendsto_iff_seq_tendsto.mpr fun σ hσ =>
    h.convergence (i ∘ σ) (c ∘ σ) m (hi.comp hσ) (hm.comp hσ)

theorem full_escape {ν : ℝ → X} (h : S.Limit D ν)
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {i : J → I} {c : J → ℝ} (hi : Tendsto i l S.cutoff)
    (hm : Tendsto (fun j => |S.location D (i j) (c j)|) l atTop) :
    Tendsto (fun j => D (S.law (i j) (c j))) l (𝓝 0) :=
  tendsto_iff_seq_tendsto.mpr fun σ hσ =>
    h.escape (i ∘ σ) (c ∘ σ) (hi.comp hσ) (hm.comp hσ)

theorem transfer [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (ha : S.Approximation) (hc : S.Rigidity) (hd : S.Detection D)
    (hne : ∃ i : ℕ → I, Tendsto i atTop S.cutoff) : ∃ ν, S.Limit D ν := by
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨_,_,ν,_,hν⟩ := S.subfamily ha hc hi₀
  refine ⟨recenter D ν, ?_, ?_, ?_, ?_⟩
  · intro i c m hi hm
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨τ,q,ν',hτ,hν'⟩ := S.subfamily ha hc (hi.comp hσ)
    rw [← S.centered_equal D hd hc hν hν']
    exact ⟨τ,S.centered_limit D hd hν' (c := c ∘ σ ∘ τ) ((hm.comp hσ).comp hτ.tendsto_atTop)⟩
  · intro i c hi hm
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨τ,q,ν',hτ,hν'⟩ := S.subfamily ha hc (hi.comp hσ)
    exact ⟨τ,S.centered_escape D hd hν' (c := c ∘ σ ∘ τ) ((hm.comp hσ).comp hτ.tendsto_atTop)⟩
  · intro m
    obtain ⟨q,hq,_⟩ := hν.realizes (m + center (D ∘ ν))
    exact ⟨q,hq⟩
  · intro he m m' hmm
    exact add_right_cancel (S.family_injective he hν hmm)

end Critical.Scheme
