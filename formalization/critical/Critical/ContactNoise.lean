import Critical.ContactPull
import Critical.ContactRegular
import Critical.LocalRefreshSample
import Critical.LocalRefreshInput

/-! Put the original Gaussian constant mode back in its own sample.
The joint law of every finite collection of fields read by the
algorithm is unchanged, including the first field. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def restore (u : ℕ → Ω) : Space Ω := (u,constantMode (Seed.copy W 0) u)

theorem restore_measurable : Measurable (restore W) :=
  measurable_id.prodMk ((Seed.copy W 0).measurable_evaluate _)

theorem restore_field (u : ℕ → Ω) : Resampling.field φ (Seed.copy W 0) i (restore W u) =
    φ.sample (Seed.copy W 0) i.ε u := by
  simp only [Resampling.field,residual,restore,sub_add_cancel]

theorem restore_law :
    (Seed.product P : Measure (ℕ → Ω)).map (m.data W φ i r j ∘ restore W) =
      (supply P).map (m.data W φ i r j) := by
  refine (Measure.map_congr ?_).trans (m.raw_law W φ i r j)
  have he (k : ℕ) := Seed.copy_sample W (m.probeAt φ k) k (scaleAt_pos i r k)
  filter_upwards [ae_all_iff.mpr he] with u hu
  funext k
  change m.entry W φ i r k.val (restore W u) =
    (m.probeAt φ k.val).sample W (scaleAt i r k.val) (u k.val)
  rcases k with ⟨_|k,hk⟩
  · rw [entry,restore_field]
    exact hu 0
  · exact hu (k+1)

def restored :=
  restrictLayer (restore_measurable W) (m.live W φ i r B c d a hn j)

theorem restored_mean {g : ℝ} {T : UnitTorusOperator} (f : UnitTorusL2)
    (hT : HeatProfile T) (hg : 0 < g) :
    maskedScore (Seed.product P) (m.restored W φ i r B c d a hn j) T g f =
      maskedScore (normalProduct (Seed.product P)) (m.live W φ i r B c d a hn j) T g f := by
  funext x
  let l := m.live W φ i r B c d a hn j
  let A := m.staged i r B c d a hn j j
  let F := scalarValue T g f (A.sample x)
  have hm : Measurable F := hT.measured hg f _
  have he (z : Space Ω) : F (m.data W φ i r j z) = scalarValue T g f (l.sample x) z := by
    unfold F A l
    rw [scalarValue,scalarValue,twoEntry,twoEntry,Trajectory.FirstContact.two,
      Trajectory.FirstContact.two,m.same_sample W φ i r B c d a hn j z x]
  have ha := m.data_measurable W φ i r j
  have hb := ha.comp (restore_measurable W)
  have h := congrArg (fun μ : Measure (Tape j) => ∫ y, F y ∂μ) (m.restore_law W φ i r j)
  dsimp only at h
  rw [integral_map hb.aemeasurable hm.aestronglyMeasurable,
    integral_map ha.aemeasurable hm.aestronglyMeasurable] at h
  simp only [Function.comp_apply,he] at h
  exact h

end Critical.Shield.Method
