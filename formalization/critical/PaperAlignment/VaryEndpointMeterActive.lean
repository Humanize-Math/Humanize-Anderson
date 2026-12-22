import Critical.PathFixedExit
import Critical.StayScreen
import Critical.ContactVolumePrefix
import Critical.TransitStopping

/-! A positive real diagonal test forces the first-contact scan to finish.
The conclusion holds for any record in the shrinking matrix corridor. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance varyMeterOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {β B : ℝ} {s : Seed.Plan β} {m : Method s.setup}
  {r : Contact.Rates} {e : TailRange} {d : Survey W φ s m 2 B}
  [StandardBorelSpace Ω] [Nonempty Ω]
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}

theorem meter_active (hb : 0 < B) (hd : β ≤ 10*s.δ)
    (hready : m.ReadyBasis φ (2+1) B)
    (hl : ExitRange φ W β B)
    (hprefix : d.PrefixEstimates r e (Outer.threshold φ + 1))
    (hT : TalentiSharpSobolev4)
    (hw : FourierForm.Bounded w) (hw' : FourierForm.flip w = w)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p : Record.Point N 2,
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 →
      matrixCube p.G (1/Real.sqrt p.i.length) →
      ε ≤ probeTest (p.law φ (Seed.copy W 0)) MatrixProbe.diag w →
      |p.c-1| < (Outer.threshold φ+1)*p.g^2/p.i.ε^2 ∧
        ActivePoint φ W s m B (Outer.threshold φ+1) r p := by
  obtain ⟨f,_,hreal,hdec,hentry⟩ := FourierForm.physical_probe hw hw'
  have hf : RealProbe f := ⟨hreal,hdec⟩
  let Y := 2*Real.exp (1/2)+1+auxCost f (contactBound β)
  let K := max 88 (max s.setup.loss.K (max r.K Y))
  have hk : 88 ≤ K := le_max_left _ _
  have hc : s.setup.loss.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hj : r.K ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hy : Y ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk
  let D := Outer.threshold φ + 1
  have he := hl s m f (by norm_num : (0:ℝ) ≤ 2) hk hc hd hy hf d.moving hready
  have hi := kernels_interior φ (Seed.copy W 0) f hf K β hK s.beta
  have ht := interior_small (Q:=Seed.product P) hf hK.le hε
  filter_upwards [hprefix.scan,d.local_scan r D,d.reaches hT,d.encounters hT,he,
    small_coupling hi,small_coupling ht,Outer.recorded_large_mass_exit φ (Seed.copy W 0) hf hε,
    eventually_ge_atTop (8*(2+1+B+1)+2),eventually_ge_atTop (256:ℝ)]
    with N ha hb' hr hn hh he' hv ho hN hN'
  intro p hx hg htest
  let R := RecordContour.original p φ (Seed.copy W 0)
  have hno (h : ResidualExit (Seed.product P) R f ε) : False := by
    have hex : SampledExit (p.law φ (Seed.copy W 0)) f ε :=
      ⟨ℕ → Ω,inferInstance,Seed.product P,R,(p.original_measurable φ (Seed.copy W 0)).aemeasurable,
        p.original_law φ (Seed.copy W 0),h⟩
    exact not_le.mpr (hex.small hw hentry) htest
  have hc' : |p.c-1| < D*p.g^2/p.i.ε^2 := lt_of_not_ge (fun h => hno (ho p h))
  refine ⟨hc',?_⟩
  by_contra hfail
  have hread := point_return p hb hN
    (fun h : ActivePoint φ W s m B D r p => h)
  have hr' := hr p r.K D hx hc'.le (hb' p (ha p hc' hx hg hread)) hfail
  have hm := m.encounter_mono W φ s p (hn p r.K hr') hj
  have hg' : matrixCube p.G (1/16) := by
    intro i l
    apply (hg i l).trans
    apply one_div_le_one_div_of_le (by norm_num)
    exact Real.le_sqrt_of_sq_le (by rw [p.size.length]; norm_num; linarith)
  have hobs := hh p hg' (m.encounter_hit W φ s p hm) R Filter.EventuallyEq.rfl
  obtain ⟨z,⟨hz⟩⟩ := he' p.i p.size R hobs
  exact hno (hv p.i p.size hz)

end Critical.Trajectory.Chart
