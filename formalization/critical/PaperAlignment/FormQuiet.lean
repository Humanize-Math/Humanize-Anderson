import PaperAlignment.FormEquality
import Critical.AlarmMaskEvidence
import Critical.AlarmMaskLens

/-! No activation is stated on the original sequence of mask amplitudes
in observation coordinates. For each fixed relative level the localized
factor vanishes strongly on test functions. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

/-- The pending decision after the observation is excluded. The amplitudes
at every fixed earlier level vanish eventually on each compact set. -/
def Sparse.Quiet (b : Sparse W v z) (d : ℕ) : Prop :=
  ∀ (i : ℕ) (K : Set (Coordinates 4)), IsCompact K →
    ∀ᶠ n in atTop, ∀ y ∈ K, (v n).plate W (b.regular n) (z n) (d+i) y = 0

variable {b : Sparse W v z}

theorem Sparse.Quiet.sub (hz : b.Quiet d) {ρ : ℕ → ℕ} (ht : StrictMono ρ) :
    (b.sub ht).Quiet d := by
  intro i K hK
  exact ht.tendsto_atTop.eventually (hz i K hK)

theorem Factors.gram_zero (g : Factors b d) (hz : b.Quiet d) (u : EuclideanRealL2)
    (k : RareWeakPDETest) (i : ℕ) :
    Tendsto (g.gram u k.asLp i) rareIteratedLimit (𝓝 0) := by
  obtain ⟨c,_,_,_,_,hc,_⟩ := mask_lens k
  have he : c.act k.asLp = k.asLp := by
    apply Lp.ext
    have hm : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value :=
      (k.smooth.continuous.memLp_of_hasCompactSupport k.compact).coeFn_toLp
    filter_upwards [c.action k.asLp,hm] with x ha hb
    rw [ha,hb,mul_comm,hc]
  obtain ⟨D,_,hv,hD⟩ := g.cut i c
  have ht : Tendsto (fun p => g.V i p k.asLp) rareIteratedLimit (𝓝 0) := by
    apply (hv k.asLp).congr'
    filter_upwards [hD k.asLp,iterated_second.eventually (hz i _ c.compact)] with p hp hn
    have hr : D p (g.V i p k.asLp) = 0 := by
      by_contra ht
      obtain ⟨x,hx,hy⟩ := hp ht
      exact hy (hn x (subset_tsupport _ hx))
    rw [he,hr,sub_zero]
  have hl := ht.norm.mul_const (g.K / (shrink q*shrink q^(d+i))*‖u‖)
  rw [norm_zero,zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((g.size i).mono ?_) hl
  intro p hp
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((g.V i p).le_of_opNorm_le hp _) (norm_nonneg _))

private def emptyCloud : Cloud where
  B _ _ := 0
  μ := 1
  pos := zero_lt_one
  nonnegative _ := .of_forall fun _ => le_rfl
  measurable _ := aestronglyMeasurable_const
  count := 0
  centre _ := Fin.elim0
  cover := by
    refine ⟨1/2,1,1,by norm_num,by norm_num,zero_lt_one,zero_lt_one,?_,?_⟩
    · intro i x
      rw [norm_zero]
      positivity
    · intro i x hh
      exact (hh rfl).elim

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)} {raw : Bool}

theorem LocalTests.quiet_eqn (r : x.LocalTests d f a raw b h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v) (hz : b.Quiet d)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    hasWeakNegativeLaplacian4 (x.R d f) (Form.rhs hs h f (x.R d f)) := by
  let ha : x.Observation d f a raw h := by
    refine ⟨emptyCloud,r.potential,r.defect,?_,r.bound⟩
    intro k i
    have hu := (r.changes k i).add (r.factor.gram_zero hz (x.R d f) k i)
    simpa only [Cloud.charge,emptyCloud,mul_zero,zero_mul,integral_zero,zero_add,sub_add_cancel] using hu
  let L' := rareEuclideanCorrection hs
  have he := hasWeakNegativeLaplacian4_of_marked_limit_tests (x.R d f) f L' h (Lp.memLp h)
    (fun _ _ => 0) 1 (by simp) (by simp; exact summable_zero) (by
      intro k
      simpa only [Cloud.Tested,Cloud.charge,ha,emptyCloud,zero_mul,mul_zero,integral_zero,tsum_zero,
        add_zero,L'] using ha.tested hr hg hs ht k)
  intro k
  rw [he k]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (L' (x.R d f))] with y hy
  simp only [Form.rhs,← show L' = rareEuclideanCorrection hs from rfl,hy,Pi.sub_apply,
    rareSummedAddedPotential,tsum_zero,mul_zero,zero_mul,sub_zero]

theorem Moved.quiet_eqn (b' : x.Moved d f h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v) (hz : b.Quiet d)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    hasWeakNegativeLaplacian4 (x.R d f) (Form.rhs hs h f (x.R d f)) := by
  obtain ⟨ρ,hρ,_,_,⟨a⟩⟩ := b'
  exact (a.localTests (fun n => hr (ρ n)) (b.sub hρ)).quiet_eqn
    (fun n => hr (ρ n)) (hg.sub hρ) (hz.sub hρ) hs (ht.comp hρ.tendsto_atTop)

end Series
end Critical.Shield.Alarm