import Critical.JointScanContinuous
import PaperAlignment.PrefixThinKernel
import PaperAlignment.PrefixWindows

/-! Continuous scan estimates with the specified heat fraction on the two test legs. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinScanning1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

def slope_σ (j : ℕ) (x : ℝ) (ψ : Test) : Space Ω → ℝ :=
  observed (supply P) id (Source.raw (Force.short_time x) ∘ r.velocity j x) ψ

theorem slope_eq_σ (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (ψ : Test) :
    slope_σ r j x ψ = insertion (supply P) (Force.short_time x) (r.field j x)
      (Force.thinLink v.p.a x) ψ := by
  have he : Source.raw (Force.short_time x) ∘ r.velocity j x =
      triple (Force.thinLink v.p.a x) ∘ Source.raw (Force.short_time x) ∘ r.field j x :=
    funext fun z => Force.thinLink_pair _ _ _ (r.field_symm h hj hx z) (field_real r h hj hx z)
  rw [slope_σ,insertion,he]

end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {a A z₁ S T : ℝ}


theorem velocities_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log v.p.i.length)^k/v.p.i.length →
        RoughWindow (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length z₀ z₁ a A →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C k (slope_σ r j x ψ)) := by
  obtain ⟨D,γ,hd,hγ,hM⟩ := Force.thinLink_bound
  obtain ⟨C,hC,hc⟩ := physical_flow W φ m h hl hb ζ₀.pos (σₕ)
    hγ hd hz₁ ha hA hs htest k
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hc.and (fits q.setup (2*Real.pi)))
  refine ⟨C,2*N₀,hC,?_⟩
  intro s v ho hlen r j hj x hx z₀ hz hzz hprice htail R hR ψ hψ
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    exact r.field_eq j x z (e z)
  rw [slope_eq_σ r ho hj hx ψ]
  generalize hV : r.field j x = V at he htail ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change u.t j ≤ (Real.exp x)^2 at h₁
  change (Real.exp x)^2 ≤ u.t (j+1) at h₂
  change j < u.k at hj'
  change 2*N₀ ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨hcost,hfit⟩ := hN₀ N (by linarith only [hn,hlen])
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (u.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hfit i start.low).patch u _ hj')
  have ht : σₕ*(Real.exp x)^2 = σₕ * radiusTime x := by unfold radiusTime; ring
  have ht' : 4*(σₕ * radiusTime x) ≤ 1 := by
    exact Force.short_unit (x := x) (pow_le_one₀ (Real.exp_pos x).le hw (n := 2))
  rw [show V = _ from funext he] at htail ⊢
  exact hcost i u hG hn' start.low hm hd' j hj' (Real.exp_pos x) h₁ h₂ hR (Force.short_time x)
    ht.le ht.ge ht' e' hz hzz hprice htail (hM hG x hw hπ) ψ hψ


variable {f : ℝ}

theorem point_window_σ (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q ζ₀.pos
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (half_pos ζ₀.pos)
  obtain ⟨E,hE,hs⟩ := Selection.thermal_modulus hD ζ₀.pos ζ₀.bound
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(σₕ * radiusTime x) ≤ 1 := by
    exact Force.short_unit (x := x) (pow_le_one₀ (Real.exp_pos x).le hw (n := 2))
  have he := h r ho hj hx hw hπ (Force.short_time x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.short_time x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.short_time x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp

theorem points_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C 8 (slope_σ r j x ψ)) := by
  obtain ⟨K,M,hK,hg⟩ := point_window_σ (L := L) (B := B) W φ m hf ha
  obtain ⟨C,N,hC,hc⟩ := velocities_σ W φ m h hl hb hz₁ (half_pos ha) le_rfl (sq_nonneg f) htest 8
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


end Critical.Shield.Alarm.OffBall.Source.Scan
