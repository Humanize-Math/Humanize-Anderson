import PaperAlignment.FormLastGroups

/-! Read the entire arc following a scheduled correction on exactly the inputs used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance postReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {s : Seed.Setup β} (m : Method s) {α : ℝ}

theorem last_actual_forms (h : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d → ∀ j < r.k,
      ∀ {w R : ℝ}, 0 < w → r.t (j+1) ≤ w^2 → w^2 ≤ (1+10*s.δ/2)*r.t (j+1) → D*w ≤ R →
      ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
      let Q := m.startAt i r B c d (matrixHeat G hG) hn j (j+1)
      FormError (Q.A u) (Q.A v) (w^2) (C*Real.exp (-(γ*(R/w)))) (testing (R/4) x) := by
  obtain ⟨M,γ,hM,hγ,ht⟩ := physical_decisions m h
  obtain ⟨D,hD,hb⟩ := form_budget s hM hγ
  have hs := s.nonneg
  have hc := Cascade.cost_pos s hM zero_lt_one
  refine ⟨D,2*(Cascade.cost s M 1 + s.M*M),γ/4,hD,by positivity,by positivity,?_⟩
  filter_upwards [ht] with N hN
  intro L B c i r d G hG hn hi hl hB hc hg hp j hj w R hw ht hu hr u v x hx
  obtain ⟨h₁,h₂⟩ := hb r hj hw ((r.drift _ hj).1.trans ht) hr
  exact (hN i r d hG hn hi hl hB hc hg hp j hj).post_local hj hM hγ hx hw ht hu h₁ h₂

theorem last_actual_snapshots (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      Seed.Principal (matrixKinetic G hG) → ∀ j < r.k, ∀ {w : ℝ}, 0 < w →
        r.t (j+1) ≤ w^2 → w^2 ≤ (1+10*s.δ/2)*r.t (j+1) → w^2 ≤ r.t r.k →
        ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t ≤ 1 →
          let a := matrixHeat G hG
          let d := matrixKinetic G hG
          let Q := m.startAt i r B c d a hn j (j+1)
          ∃ p : Tape j → Medium a d (w^2) (10*s.δ),
            (∀ u, (p u).U = Q.V u) ∧ Measurable (Source.joint (fun u => heat ht (p u))) ∧
            Source.Local (fun u => heat ht (p u)) w H γ := by
  obtain ⟨D,H,c₀,hD,hH,hc,he⟩ := last_actual_forms m h
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have htail : DiagonalTail α σ := diagonal_tail hα σ
  obtain ⟨C,γ,_,hγ,hbase⟩ := htail.sources hα
  obtain ⟨κ,hκ,hlocal⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨T,ht'⟩ := s.good
  refine ⟨constant D H c₀ κ γ (10*s.δ) C, speed c₀ κ γ,
    constant_nonneg hH.le hd _ _ _ _ _,speed_pos hc hκ hγ,?_⟩
  filter_upwards [he,fits s m.width.B, fits s (2*Real.pi), eventually_ge_atTop T]
    with N hf hfit hπ hN
  intro L B c i r G hG hn hi hl hb hm hp j hj w hw hw₁ hw₂ hw₃ t ht h₁ h₂ h₃ a d Q
  have hu : w ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hw₃.trans (r.unit _ le_rfl)) zero_le_one
  have hπ' : 2*Real.pi*w ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw₃)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hπ i hi).patch r _ le_rfl)
  have hh := hbase hw hu hπ' ht h₁ h₂ h₃ hG
  obtain ⟨p,hp',_,hcost⟩ := last_snapshots i m r B c hn j hG (hfit i hi) (ht' N hN i hi) hp
    (base_clipped i B c d j hl hb hm) hj hw hw₁ hw₂
  refine ⟨p,hp',?_,local_heat hh hw hu hd hκ (zero_le_one.trans hD) hH.le hc p
    (fun u => hlocal hw hu hπ' hG _ (hcost _)) ?_⟩
  · have hm' := snapshot_measurable Q p (m.base_ref i r B c d a hn j (j+1)) hp'
    exact Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField ht (fun u => (p u).effective) hm')
  · intro R hR u v z hz
    have hh' (u) : ham (p u) = Q.A u := by
      unfold ham Q
      rw [hp',Sample.A,m.base_ref]
    rw [hh',hh']
    exact hf i r d hG hn hi hl hb hm rfl hp j hj hw hw₁ hw₂ hR hz

end Critical.Shield.Alarm.OffBall.Collar
