import Critical.PairPostTape

/-! Uniform localisation of the post-insertion field on the completed
tape. The incoming and outgoing endpoints have the same heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance pairPostLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {s : Seed.Setup β} (m : Method s) {α : ℝ}

theorem post_snapshots_local (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      Seed.Principal (matrixKinetic G hG) → ∀ j < r.k, ∀ {w : ℝ}, 0 < w →
        w^2 = r.t (j+1) →
        ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t ≤ 1 →
          let a := matrixHeat G hG
          let d := matrixKinetic G hG
          let Q := m.startAt i r B c d a hn j (j+1)
          ∃ p : Tape j → Medium a d (w^2) (10*s.δ),
            (∀ u, (p u).U = Q.V u) ∧ (∀ u, Decay.Prepared (p u).U w heatCost) ∧
            Measurable (Source.joint (fun u => heat ht (p u))) ∧
            Source.Local (fun u => heat ht (p u)) w H γ := by
  obtain ⟨D,H,c₀,hD,hH,hc,he⟩ := post_forms h
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have htail : DiagonalTail α σ := diagonal_tail hα σ
  obtain ⟨C,γ,_,hγ,hbase⟩ := htail.sources hα
  obtain ⟨κ,hκ,hlocal⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨T,ht'⟩ := s.good
  refine ⟨constant D H c₀ κ γ (10*s.δ) C, speed c₀ κ γ,
    constant_nonneg hH.le hd _ _ _ _ _,speed_pos hc hκ hγ,?_⟩
  filter_upwards [he,fits s m.width.B, fits s (2*Real.pi), eventually_ge_atTop T]
    with N hf hfit hπ hN
  intro L B c i r G hG hn hi hl hb hm hp j hj w hw hw₀ t ht h₁ h₂ h₃ a d Q
  have hw₂ := hw₀.le
  have hu : w ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hw₂.trans (r.unit _ hj)) zero_le_one
  have hπ' : 2*Real.pi*w ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw₂)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hπ i hi).patch r _ hj)
  have hh := hbase hw hu hπ' ht h₁ h₂ h₃ hG
  obtain ⟨p,hp',_,hcost⟩ := post_snapshots i m r B c hn j hG (hfit i hi) (ht' N hN i hi) hp
    (base_clipped i B c d j hl hb hm) hj hw hw₀
  refine ⟨p,hp',hcost,?_,local_heat hh hw hu hd hκ (zero_le_one.trans hD) hH.le hc p
    (fun u => hlocal hw hu hπ' hG _ (hcost _)) ?_⟩
  · have hm' := snapshot_measurable Q p (m.base_ref i r B c d a hn j (j+1)) hp'
    exact Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField ht (fun u => (p u).effective) hm')
  · intro R hR u v z hz
    have hh' (u) : ham (p u) = Q.A u := by
      unfold ham Q
      rw [hp',Sample.A,m.base_ref]
    rw [hh',hh']
    exact hf i r d hG hn hi hl hb hm rfl hp j hj hw hw₀.ge
      (hw₂.trans (le_mul_of_one_le_left (r.pos _).le (by norm_num))) hR hz

end Critical.Shield.Alarm.OffBall.Collar


