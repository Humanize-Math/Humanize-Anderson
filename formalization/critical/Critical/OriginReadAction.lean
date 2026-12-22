import Critical.ResidualActions

/-! Replay under the physical clipping condition on an arbitrary grid. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {s : Seed.Setup β} {m : Method s}

theorem flexible_trials (m : Method s) (h : m.Profiles) :
    ∃ K C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ N in atTop,
    ∀ {τ n B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N τ) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → Fits s N n (2*Real.pi) →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, (∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8) → m.Trials i r B c d (matrixHeat G hG) hn j (10*s.δ) K C b := by
  obtain ⟨b,K,hb,hp⟩ := h
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,c₀,hC,hc₀,hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨K,C,c₀,hC,hc₀,?_⟩
  filter_upwards [meshes hp s ]
    with N hloc
  intro τ n B c i r d G hG hn fit good hπ hg hd' j hj hv
  let a := matrixHeat G hG
  have gap (k : ℕ) (hk : k ≤ j) (u : Tape j) :
      Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A u))
        (r.t (k+1)) (10*s.δ) :=
    m.replay_gap i r B c d hn j hG fit hg hd' good u (hv u)
      k (hk.trans_lt hj)
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_one.mpr (r.unit _ (hk.trans_lt hj))
  refine ⟨gap,?_,?_⟩
  · intro k hk y l
    exact (weight_lower (Real.sqrt_pos.mpr (r.pos _)) (short k hk) hb y _).trans
      (hloc r k (hk.trans_lt hj) y l)
  · intro k hk u y R t w H l f hf
    let z := m.startAt i r B c d a hn j k
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have ht : w^2 = r.t (k+1) := Real.sq_sqrt (r.pos _).le
    have hz : z.ref.D = (matrixKinetic G hG).D :=
      (congrArg Kinetic.D (m.base_ref i r B c d a hn j k)).trans hg
    have hv : Decay.Prepared (z.V u) w (max heatCost D) :=
      Decay.Prepared.mono (m.replay_cost i r B c d a hn j fit good k (hk.trans_lt hj) u)
        (le_max_left _ D)
    have hu : Decay.KernelCost f w α (max heatCost D) := by
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := G) (hG := hG)
      rw [hh]
      intro ψ κ hψ hκ
      exact (hmat hH' hw (short k hk) (hπ.patch r _ (hk.trans_lt hj)) hψ hκ).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    have hg' : Screen.Lower f (Screen.form (z.A u)) (w^2) (10*s.δ) := by
      rw [ht]
      exact hf.above.lower (r.pos _) (gap k hk u)
    have hh := hritz hw (short k hk) z u hG hz hv f hu hg' y
      ((m.probes w).p l y) (hloc r k (hk.trans_lt hj) y l) R H
    rw [ht] at hh
    exact hh

theorem flexible_decisions (m : Method s) (h : m.Profiles) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {τ n B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N τ) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → Fits s N n (2*Real.pi) →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, (∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8) → LocalAmounts m i r B c d (matrixHeat G hG) hn j M γ := by
  obtain ⟨K,C,b,hC,hb,ht⟩ := flexible_trials m h
  obtain ⟨M,γ,hM,hγ,hd⟩ := decisions m K (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) hC hb
  refine ⟨M,γ,hM,hγ,?_⟩
  filter_upwards [ht] with N hN
  intro τ n B c i r d G hG hn fit good hπ hg hp j hj hv
  exact hd i r B c d (matrixHeat G hG) hn j hj (hN i r d hG hn fit good hπ hg hp j hj hv)

theorem flexible_actions (h : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {τ n B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N τ) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → Fits s N n (2*Real.pi) →
      d.D = (matrixKinetic G hG).D → Seed.Principal d → ∀ j < r.k, (∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8) →
      ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → w^2 ≤ 2*r.t (j+1) → D*w ≤ R →
      ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
      let Q := m.startAt i r B c d (matrixHeat G hG) hn j j
      ∀ f : UnitTorusL2, Inside f x (R/4) → w^2*‖Q.V u f-Q.V v f‖ ≤ C*Real.exp (-(γ*(R/w)))*‖f‖ := by
  obtain ⟨M,γ,hM,hγ,ht⟩ := flexible_decisions m h
  obtain ⟨D,hD,hb⟩ := form_budget s hM hγ
  refine ⟨D,2*Cascade.cost s M 1,γ/4,hD,mul_pos (by norm_num) (Cascade.cost_pos s hM zero_lt_one),by positivity,?_⟩
  filter_upwards [ht] with N hN
  intro τ n B c i r d G hG hn fit good hπ hg hp j hj hv w R hw ht hu hr u v x hx Q f hf
  obtain ⟨h₁,h₂⟩ := hb r hj hw ht hr
  have hform := (hN i r d hG hn fit good hπ hg hp j hj hv).action hj hM hx h₁ f hf
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ) (Cascade.cost _ _ _),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hform.trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (by norm_num)

end Critical.Shield.Alarm.OffBall.Collar


