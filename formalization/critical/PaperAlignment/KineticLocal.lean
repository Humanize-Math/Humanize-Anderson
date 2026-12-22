import PaperAlignment.KineticCloud

/-! Indexed moving tests imply the physical weak equation and its critical fourth moment. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance weakCubeSeriesBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem end_equation {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B branch (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := (((hF.mono_left finer).sub hB).add (hV.mono_left finer)).add (hE.mono_left finer)
  have hh := tendsto_nhds_unique (((hD.add hL).mono_left finer).congr' (.of_forall he)) ha
  linarith only [hh]

theorem cube_local_solution (r : x.LocalTests d f a raw b V)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : CubeMatrices F v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (PhysicalSolution h V (x.R d f) f hs) := by
  obtain ⟨c,hc⟩ := r.factor.limit (x.R d f)
  have he : CubeTested h c (x.R d f) V f hs := by
    intro k
    have hu (i : ℕ) : Tendsto (x.cost d f a raw k i) branch
        (𝓝 (c.charge (x.R d f) k i)) := by
      have hh := ((r.changes k i).mono_left finer).add (hc k i)
      simpa only [sub_add_cancel,zero_add] using hh
    refine end_equation (test_kinetic x hg a d f k) (test_correction h x hg a d f k hs ht)
      (dominated_branch hu (r.bound k)) (r.potential k) (a.forcing k f) (r.defect k) ?_
    intro p
    exact (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p)
  obtain ⟨γ,M,hγ,hu,hM,hc,_⟩ := x.morrey_uniform hr b.large d f
  exact cube_cloud_solution h he hγ (by linarith only [hu]) hM (fun y _ => hc y _)

end Critical.Modes.Anisotropic
