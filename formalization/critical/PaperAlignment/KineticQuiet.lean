import PaperAlignment.KineticIdentified
import PaperAlignment.FormQuiet

/-! Vanishing insertion amplitudes give the exact unscreened equation in the limiting metric. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingQuietBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) {x : Series v z} {d : ℕ} {f : H}
  {a : TestingScale (windows v z)} {raw : Bool} {b : Sparse W v z}



private theorem quiet_finish {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B branch (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := (((hF.mono_left finer).sub hB).add (hV.mono_left finer)).add (hE.mono_left finer)
  have hh := tendsto_nhds_unique (((hD.add hL).mono_left finer).congr' (.of_forall he)) ha
  linarith only [hh]

theorem quiet_tests (r : x.LocalTests d f a raw b V)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : CubeMatrices F v) (hz : b.Quiet d)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    hasWeakNegativeLaplacian4 (unitary h (x.R d f))
      (Form.rhs hs (potential h V) (unitary h f) (unitary h (x.R d f))) := by
  let u := x.R d f
  let T := correction h hs
  have hw : WeakElliptic (Fᵀ*F) u (fun y =>
      (f - T u : H) y + rareFormFirstSource V (fun _ => 0) 1 u y) := by
    have he := weak_of_cube_tests (Fᵀ*F) u f T V (Lp.memLp V)
      (fun _ _ => 0) 1 (by simp) (by simp; exact summable_zero) (by
        intro k
        have hu (i : ℕ) : Tendsto (x.cost d f a raw k i) branch (𝓝 0) := by
          have hh := (r.changes k i).add (r.factor.gram_zero hz u k i)
          simpa only [u,sub_add_cancel,zero_add] using hh.mono_left finer
        have hh := quiet_finish (test_kinetic x hg a d f k) (test_correction h x hg a d f k hs ht)
          (dominated_branch hu (r.bound k)) (r.potential k) (a.forcing k f) (r.defect k)
          (fun p => (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p))
        simpa only [mul_zero,zero_mul,integral_zero,tsum_zero,add_zero,one_mul] using hh)
    intro k
    rw [he k]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (T u)] with y hy
    simp only [hy,Pi.sub_apply,rareFormFirstSource,rareSummedAddedPotential,
      tsum_zero,mul_zero,zero_mul,sub_zero]
  refine weak_pull h (unitary_coe h u) ?_ hw
  refine Filter.EventuallyEq.trans ?_ (pull_source h hs f u V 1 (fun _ => 0))
  exact .of_forall fun y => by simp [Form.rhs,rareFormFirstSource,u]

theorem quiet_moved (r : x.Moved d f V)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : CubeMatrices F v) (hz : b.Quiet d)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    hasWeakNegativeLaplacian4 (unitary h (x.R d f))
      (Form.rhs hs (potential h V) (unitary h f) (unitary h (x.R d f))) := by
  obtain ⟨ρ,hρ,_,_,⟨g⟩⟩ := r
  exact quiet_tests h (g.localTests (fun n => hr (ρ n)) (b.sub hρ))
    (fun n => hr (ρ n)) (hg.sub hρ) (hz.sub hρ) hs (ht.comp hρ.tendsto_atTop)

end Critical.Modes.Anisotropic
