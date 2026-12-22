import Critical.JointScanJumps
import PaperAlignment.ShapeSegment

/-! Common choices of the palette, the physical flow estimate and
the two bounds for the tape on a moving shape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
open TwoLoop.Return.FinitePart
local instance segColorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)

theorem segment_colored (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {N ρ R : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W (segment φ χ t₀ ht₀) i r j) F ρ i.length S k →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (Colored (supply P) i.length (ρ/R) C k
        (observed (supply P) (m.data W (segment φ χ t₀ ht₀) i r j) F ψ)) := by
  obtain ⟨D,hD,hm⟩ := weight_mass
  obtain ⟨K,hK,hlocal⟩ := local_normalized hγ hh ha
  have hsep := m.separation_pos (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  let U := 2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  have hU : 0 ≤ U := by unfold U; positivity
  let M := (8*(2*K+U)+3)^4
  obtain ⟨E₀,hE₀,hmom⟩ := normalized
  let C := 1 + D + M + E₀*A*S
  have h₀ : 0 ≤ M := by unfold M; positivity
  have hcost : 0 ≤ E₀*A*S := by positivity
  have hc : 1 ≤ C := by unfold C; linarith only [hD,h₀,
    hcost]
  refine ⟨C,hc,?_⟩
  intro t₀ ht₀ N ρ R i r j hj hi hρ hu hle ht F hf hloc hm' ψ hψ
  have hr := hρ.trans_le hle
  have hq : 0 < ρ/R := div_pos hρ hr
  obtain ⟨n,hn,h₁,h₂⟩ := grid_number hρ hu
  have hd : 0 ≤ m.padding (segment φ χ t₀ ht₀) i r j :=
    (mul_nonneg i.positive.le (segment φ χ t₀ ht₀).radius_nonneg).trans (le_max_left _ _)
  obtain ⟨b,hb₁,hb₂⟩ := palette (q := ρ/R) hn hρ h₁ hK hU hd
    (margin_bound m i r hl hb hj hρ ht)
  let Y := m.data W (segment φ χ t₀ ht₀) i r j
  have hy : Measurable Y := m.data_measurable W (segment φ χ t₀ ht₀) i r j
  have hwt := (hm hn hρ hr hle h₁ h₂).trans
    (by unfold C; linarith only [h₀,hcost] : D ≤ C)
  have hc' : M ≤ C := by unfold C; linarith only [hD,hcost]
  have hc'' : E₀*A*S ≤ C := by unfold C; linarith only [hD,h₀]
  have hcount := hb₂.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hp := hmom hn hρ hr hle h₂ ha hs hi hy hf hm' ψ hψ
  have hp' (u : Cubes n) (p : ℕ) :
      (∫ z, |cell ρ R F ψ u (Y z)|^p ∂(supply P)) ≤ scalar C i.length k p ^ p := by
    have hlog := Real.log_nonneg hi
    have hpos : 0 ≤ scalar (E₀*A*S) i.length k p := by unfold scalar; positivity
    exact (hp u p).2.trans (pow_le_pow_left₀ hpos (scalar_mono hi hc'' k p) p)
  exact grid_colored W (segment φ χ t₀ ht₀) m i r hj hn (by unfold OffBall.reading; positivity : 0 < OffBall.reading K (ρ/R) ρ)
    hb₁ hq hc hcount (cellWeight R) (weight_small R) hwt (cell ρ R F ψ)
    (measurable_cell hf _ _ _) (fun u p => (hp u p).1) hp'
    (hlocal hn hρ hr hle h₂ hloc ψ hψ) _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))

variable {α D z₁ a₀ T : ℝ}

theorem segment_physical_flow (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hα : 0 < α) (σ : ℝ) (hg : 0 < γ) (hd : 0 ≤ D)
    (hz₁ : 0 < z₁) (ha : 0 < a₀) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → |c-1| ≤ L/i.ε^2 → Seed.Principal (matrixKinetic G hG) →
      ∀ j < r.k, ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → w^2 ≤ r.t (j+1) → w ≤ R →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ σ*w^2 → 4*t ≤ 1 →
        let a := matrixHeat G hG
        let d := matrixKinetic G hG
        let Q := (m.live W (segment φ χ t₀ ht₀) i r B c d a hn j).start
        ∀ b : ∀ z, Stage a (Q.A z) (w^2) (10*s.δ),
        let V (z) := -Q.V z + Q.V z * (b z).R * Q.V z
        ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log i.length)^k/i.length →
          RoughWindow (supply P) V ht w i.length z₀ z₁ a₀ A →
          ∀ {M : Test}, Link M w D γ → ∀ ψ : Test,
          (∀ x y, ‖ψ (x,y)‖ ≤ (T/R^2)*coarsePolynomialWeight R x) →
          Nonempty (Colored (supply P) i.length (w/R) C k (insertion (supply P) ht V M ψ)) := by
  obtain ⟨H,d₀,hH,h₀,hwaves⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨K,b,hK,hb',hlocal⟩ := local_flow hg h₀ hd hH
  obtain ⟨E,hE,hmom⟩ := flow_moments hg h₀ hd hH hz₁ ha hA hs
  obtain ⟨C,hC,hc⟩ := segment_colored W φ χ m hl hb hb' hK htest hE k
  refine ⟨C,hC,?_⟩
  filter_upwards [hwaves,eventually_ge_atTop (1:ℝ)] with N hN hn'
  intro t₀ ht₀ c i r G hG hn hi hm hp j hj w R hw hw₁ hw₂ hR t ht h₁ h₂ h₃ a d Q b V z₀ hz hzz hprice
    htail M hM ψ hψ
  obtain ⟨p,hp',hF,hdec⟩ := hN i r hG hn hi hl hb hm hp j hj hw hw₁ hw₂ ht h₁ h₂ h₃
  let Y := m.data W (segment φ χ t₀ ht₀) i r j
  let F (u : Tape j) := Source.raw ht (p u).effective
  have he (z) : V z = (p (Y z)).effective := snapshot_match i m r B c hn j W (segment φ χ t₀ ht₀) p hp' z (b z)
  have he' (z) : F (Y z) = Source.raw ht (V z) := congrArg (Source.raw ht) (he z).symm
  have hy : Measurable Y := m.data_measurable W (segment φ χ t₀ ht₀) i r j
  have hv (f) : Measurable (fun z => V z f) := by
    simp_rw [he]
    exact (snapshot_measurable (m.startAt i r B c d a hn j j) p (m.base_ref i r B c d a hn j j)
      hp' f).comp hy
  have hsym (z f g) : ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ := by
    rw [he z]
    exact (p (Y z)).symm_eff f g
  have hlen := hn'.trans hi
  have hu : w ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hw₂.trans (r.unit _ hj)) zero_le_one
  have hvar : Moments (supply P) Y (triple M ∘ F) w i.length E k :=
    hmom ht hw hlen hz hzz hv hsym htail hy hF he' hdec.edges k hprice hM
  have hx : insertion (supply P) ht V M ψ = observed (supply P) Y (triple M ∘ F) ψ := by
    have eq : (triple M ∘ Source.raw ht ∘ V) ∘ id = (triple M ∘ F) ∘ Y :=
      funext fun z => congrArg (triple M) (he' z).symm
    rw [insertion,observed,observed,eq]
  rw [hx]
  exact hc ht₀ i r hj hlen hw hu hR hw₁ _ (triple_measurable hF M) (hlocal hw hM hdec) hvar ψ hψ

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace NNReal
local instance segScanJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}


theorem segment_tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W (segment φ χ t₀ ht₀) m v.p j (Real.exp x) H b (Source.raw ht ∘ r.field j x) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    exact r.field_eq j x z (e z)
  generalize hV : r.field j x = V at he ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change 2*D ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨p,hp',hF,hdec⟩ := hD N (by linarith only [hn,hlen]) i u hG hn' start.low
    start.hl start.hb hm hd' j hj' (Real.exp_pos x) h₁ h₂ ht ht₁ ht₂ ht₃
  refine ⟨_,hF,hdec,?_⟩
  funext z
  exact congrArg (Source.raw ht) ((he z).trans (snapshot_match i m u B c hn' j W (segment φ χ t₀ ht₀) p hp' z (e' z)))

theorem segment_tape_changes (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j < r.k →
      HasTape W (segment φ χ t₀ ht₀) m v.p (j+1) (crossRadius v.p.r j) H b (changeAt r j) := by
  obtain ⟨H,b,N₀,hH,hb,hh⟩ := segment_tape_sources (L := L) (B := B) W φ χ m h (by norm_num : (0:ℝ)<1/8) (1/8)
  refine ⟨2*H,b,N₀,by positivity,hb,?_⟩
  intro t₀ ht₀ s v ho hl r j hj
  let x := r.logRadius (j+1)
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hi := (r.interval (r.incoming hj)).2.trans (v.p.r.unit _ ((hj.trans_le r.prior).trans v.inside))
    change (Real.exp x)^2 ≤ 1 at hi
    unfold radiusTime
    linarith only [hi]
  rw [← jump_radius r hj]
  exact HasTape.difference W (segment φ χ t₀ ht₀) m
    (hh ht₀ ho hl r (j+1) hj x (r.outgoing hj) (Force.eighth x) h₀.le h₀.ge ht)
    (hh ht₀ ho hl r j hj.le x (r.incoming hj) (Force.eighth x) h₀.le h₀.ge ht)

theorem segment_jumps (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j < r.k →
      ∀ {R : ℝ}, crossRadius v.p.r j ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (crossRadius v.p.r j/R) C k (pulse r j ψ)) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := segment_tape_changes (L := L) (B := B) W φ χ m h
  obtain ⟨A,hA,hM⟩ := jump_moments q
  obtain ⟨C,hC,hc⟩ := segment_colored W φ χ m hl hb hb' hH htest hA k
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨C,max N₁ (max N₂ (2*N₃)),hC,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj R hr ψ hψ
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : crossRadius v.p.r j ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ hj')
  have ht : v.p.r.t (j+1) ≤ (crossRadius v.p.r j)^2 := (Real.sq_sqrt (v.p.r.pos _).le).ge
  obtain ⟨F,hF,hlocal,he⟩ := htape ht₀ ho hn₁ r j hj
  have hvar := hm' r ho rfl hj hπ k
  rw [he] at hvar
  rw [pulse,he]
  have hi := lt_of_le_of_lt (hj.trans_le r.prior) v.inside
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc ht₀ i u hi hlen' hw hu hr ht F hF hlocal hvar ψ hψ

end Critical.Shield.Alarm.OffBall.Source.Scan
end
