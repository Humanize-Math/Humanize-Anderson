import PaperAlignment.FormCentreWindows

/-! Containment for topological supports and every accumulating sequence of changes. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection.Centres
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Topology Set Classical
open scoped FixedMass NNReal InnerProductSpace
local instance centreClosedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

local notation "X₄" => Coordinates 4
variable {K : ℕ}

variable {A : ℕ → ℕ → Set X₄} {w : ℕ → ℕ → ℝ} {η : ℕ → ℝ}

theorem Covers.closed {S : Set X₄} {r M : ℝ} {p : Fin K → X₄}
    (h : Covers S r (M+1) p) : Covers (closure S) r M p := by
  let U := ⋃ i, Metric.closedBall (p i) r
  have hc : IsClosed (U ∪ {x : X₄ | M+1 ≤ ‖x‖}) :=
    (isClosed_iUnion_of_finite (fun i => Metric.isClosed_closedBall)).union
      (isClosed_le continuous_const continuous_norm)
  have he : closure S ⊆ U ∪ {x : X₄ | M+1 ≤ ‖x‖} := by
    refine closure_minimal ?_ hc
    intro x hx
    rcases le_total ‖x‖ (M+1) with hm|hm
    · obtain ⟨i,hi⟩ := h x hx hm
      exact Or.inl (mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr hi⟩)
    exact Or.inr hm
  intro x hx hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((he hx).resolve_right
    (not_le_of_gt (hm.trans_lt (lt_add_one _))))
  exact ⟨i,Metric.mem_closedBall.mp hi⟩

theorem Fixed.closed (h : Fixed A η K) :
    Fixed (fun n d => closure (A n d)) η K := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun d M hm ε he => ?_⟩
  exact (hc d (M+1) (by linarith) ε he).mono (fun _ hn => hn.closed)

def limitPoints (S : ℕ → Set X₄) : Set X₄ :=
  {x | ∃ (ρ : ℕ → ℕ) (u : ℕ → X₄), StrictMono ρ ∧ (∀ n, u n ∈ S (ρ n)) ∧
    Tendsto u atTop (𝓝 x)}

theorem Fixed.limits (h : Fixed A η K) :
    ∃ c : ℕ → Fin K → X₄, ∀ d : ℕ, ∀ x ∈ limitPoints (fun n => A n d),
      ∃ i, dist x (c d i) ≤ η d := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  rintro d x ⟨ρ,u,hρ,hu,ht⟩
  by_contra! h
  have ha (i : Fin K) : ∀ᶠ ε : ℝ in 𝓝[>] 0, η d + ε < dist x (c d i) := by
    exact (show Tendsto (fun ε : ℝ => η d+ε) (𝓝[>] 0) (𝓝 (η d)) by
      simpa using (tendsto_const_nhds (x := η d)).add
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) from tendsto_id.mono_left nhdsWithin_le_nhds)
      ).eventually (gt_mem_nhds (h i))
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (eventually_all.mpr ha)).exists
  have hb (i : Fin K) : ∀ᶠ n in atTop, η d + ε < dist (u n) (c d i) :=
    (ht.dist tendsto_const_nhds).eventually (lt_mem_nhds (he i))
  have hm := ht.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))
  obtain ⟨n,hn,hm',ht'⟩ := (hm.and ((eventually_all.mpr hb).and
    (hρ.tendsto_atTop.eventually (hc d (‖x‖+1) (by simp) ε hε)))).exists
  obtain ⟨i,hi⟩ := ht' (u n) (hu n) hn.le
  exact not_lt_of_ge hi (hm' i)

end Critical.Shield.Alarm.Selection.Centres
