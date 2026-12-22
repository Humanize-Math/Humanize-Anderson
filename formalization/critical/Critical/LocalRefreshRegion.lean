import Critical.LocalRefreshInput

/-! The two tapes coincide on the exterior. In the dependency ball the
changed tape instead agrees with the independent second supply. Both
statements hold on one event for all spatial points and all entries. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable (t : Fin (r.tiles j).n)

def bloc (n : ℝ) : Set UnitTorus :=
  testing (m.cellRadius r n j + m.padding φ i r j) ((r.tiles j).center t)

theorem bloc_measurable (n : ℝ) : MeasurableSet (m.bloc φ i r j t n) :=
  measurableSet_closedBall

def refresh (n : ℝ) := m.mixed W φ i r j (m.bloc_measurable φ i r j t n)

theorem refresh_measurable (n : ℝ) : Measurable (m.refresh W φ i r j t n) :=
  m.mixed_measurable W φ i r j _

theorem refresh_law (n : ℝ) : (twin P).map (m.refresh W φ i r j t n) =
    (supply P).map (m.data W φ i r j) := m.mixed_law W φ i r j _

theorem refresh_inside (hn : 0 < n) (hj : j < r.k) :
    let E := testing (m.cellRadius r n j) ((r.tiles j).center t)
    ∀ᵐ p ∂twin P, parts E (m.refresh W φ i r j t n p) = parts E (m.raw W φ i r j p.2) := by
  intro E
  have he (b : Fin (j+2)) : ∀ᵐ p ∂twin P, ∀ z ∈ E,
      m.refresh W φ i r j t n p b z = m.raw W φ i r j p.2 b z :=
    (paired P b.val).quasiMeasurePreserving.ae
      ((m.probeAt φ b.val).sample_eq_replacement_inside_resampling W W
        (scaleAt_pos i r b.val) _ (m.cellRadius_pos r hn j).le _
        (m.bloc_measurable φ i r j t n) (Metric.closedBall_subset_closedBall
          (add_le_add le_rfl (m.scaleAt_bound φ i r j hj b))))
  filter_upwards [ae_all_iff.mpr he] with p hp
  funext b
  apply ContinuousMap.ext
  intro z
  exact congrArg Complex.re (hp b z.1 z.2)

theorem refresh_event (hn' : 1 ≤ n) (hj : j < r.k) :
    ∀ᵐ p ∂twin P, m.refresh W φ i r j t n p ∈ m.event i r B c d a hn j t ↔
      m.raw W φ i r j p.2 ∈ m.event i r B c d a hn j t := by
  filter_upwards [m.refresh_inside W φ i r j t hn hj] with p hp
  exact ⟨m.event_local i r B c d a hn j hn' hj t hp,
    m.event_local i r B c d a hn j hn' hj t hp.symm⟩

private theorem outside (φ : UnitTorusMollifier) {ε : ℝ} (he : 0 < ε)
    (x : UnitTorus) {R b : ℝ} (hb : ε * φ.radius ≤ b)
    {A : Set UnitTorus} (hA : MeasurableSet A) (ha : A = testing (R+b) x) :
    ∀ᵐ p ∂(P : Measure Ω).prod (P : Measure Ω), ∀ z : UnitTorus, R+2*b < dist z x →
      φ.sample (regionalResampledWhiteNoise W W Aᶜ hA.compl) ε p z =
      φ.sample W ε p.1 z := by
  let E := {z : UnitTorus | R+2*b < dist z x}
  by_cases hn : Nonempty E
  · letI := hn
    let d := TopologicalSpace.denseSeq E
    let V := regionalResampledWhiteNoise W W Aᶜ hA.compl
    have hh (l : ℕ) : ∀ᵐ p ∂(P : Measure Ω).prod (P : Measure Ω),
        φ.sample V ε p (d l).1 = φ.sample W ε p.1 (d l).1 := by
      have hh' : Metric.closedBall (d l).1 (0+ε*φ.radius) ⊆ Aᶜ := by
        intro z hz h
        rw [ha] at h
        change dist z x ≤ R+b at h
        change dist z (d l).1 ≤ 0+ε*φ.radius at hz
        have hd : R+2*b < dist (d l).1 x := (d l).2
        linarith only [dist_triangle (d l).1 z x,dist_comm (d l).1 z,h,hz,hd,hb]
      filter_upwards [φ.sample_eq_after_outsideResampling W W he (d l).1 le_rfl _ hA.compl hh']
        with p hp
      exact hp _ (Metric.mem_closedBall_self le_rfl)
    filter_upwards [ae_all_iff.mpr hh] with p hp
    have heq : (fun z : E => φ.sample V ε p z.1) = fun z : E => φ.sample W ε p.1 z.1 :=
      (TopologicalSpace.denseRange_denseSeq E).equalizer
        ((φ.sample V ε p).continuous.comp continuous_subtype_val)
        ((φ.sample W ε p.1).continuous.comp continuous_subtype_val) (funext hp)
    exact fun z hz => congrFun heq (⟨z,hz⟩ : E)
  · exact ae_of_all _ fun _ z hz => (hn ⟨⟨z,hz⟩⟩).elim

theorem refresh_outside (n : ℝ) (hj : j < r.k) :
    ∀ᵐ p ∂twin P, ∀ b, ∀ z : UnitTorus,
      m.cellRadius r n j + 2*m.padding φ i r j < dist z ((r.tiles j).center t) →
      m.refresh W φ i r j t n p b z = m.raw W φ i r j p.1 b z := by
  apply ae_all_iff.mpr
  intro b
  exact (paired P b.val).quasiMeasurePreserving.ae
    (outside W (m.probeAt φ b.val) (scaleAt_pos i r b.val) _
      (m.scaleAt_bound φ i r j hj b) (R := m.cellRadius r n j)
      (m.bloc_measurable φ i r j t n) rfl)

end Method
end Critical.Shield
