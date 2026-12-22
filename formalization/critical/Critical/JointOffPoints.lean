import Critical.JointOffRoughGrid

/-! Uniform concentration for the actual arc, with the input reduced
to scalar weighted point tests at logarithmic separations. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {a z₁ T f : ℝ}

theorem point_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨E,hE,hs⟩ := modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (interval m r hj hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.eighth x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.eighth x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.eighth x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp

theorem points (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C 8 (slope r j x ψ)) := by
  obtain ⟨K,M,hK,hg⟩ := point_window (L := L) (B := B) W φ m hf ha
  obtain ⟨C,N,hC,hc⟩ := velocities W φ m h hl hb hz₁ (half_pos ha) le_rfl (sq_nonneg f) htest 8
  obtain ⟨D,hd⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,C,max (max M N) (max D 1),hK,hC,?_⟩
  intro s v ho hlen r j hj x hx hp
  obtain ⟨hm,hn⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨hd',hi⟩ := max_le_iff.mp (le_of_max_le_right hlen)
  have he := finalRoughThreshold_normalization (strength := f) v.p.i.length_pos 4
  have he' : roughThreshold f v.p.i.length 4 ^ 2 ≤
      f^2*(1+Real.log v.p.i.length)^8/v.p.i.length := by
    rw [le_div_iff₀ v.p.i.length_pos,mul_comm]
    exact he.le
  intro R hR
  exact hc ho hn r j hj x hx (threshold hf hi).le (hd _ hd').le he' (hg ho hm r j hj x hx hu hp) hR

end Critical.Shield.Alarm.OffBall.Source
