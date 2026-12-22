import PaperAlignment.VaryEndpointBands
import PaperAlignment.VaryEndpointComplete

/-! Compactness at all the retained masses of actual anisotropic
terminal matrices. The bands are produced by kinetic shooting, they
are not prescribed in advance. No identification of their midpoint
with the detector center is used here. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixRetainedCompactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {x : ℕ → VaryEndpoint.Frame}



open MatrixStart
variable {u}



open Shooting

theorem retained_bands_compact
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ (α D : ℝ) (b : MassBox φ), 0 < α ∧ 0 < D ∧
    ∃ᶠ k in atTop, ∃ I : ℕ → Interval, (∀ n, (I n).1 < (I n).2) ∧
      IsCompact (closure (⋃ n, (x n).law φ W '' points (I n))) ∧
      ∀ᶠ n in atTop, points (I n) ⊆ points (b.ends (x n).i) ∧
        ∀ z ∈ points (I n), NearDyadic φ W k D α (x n) z := by
  obtain ⟨ρ,hρ,hβ⟩ := matrix_motion_complete φ W hw
  obtain ⟨_,α,d,_,_,hp,hq,h⟩ := hβ.exists
  have ha := hρ.trans_le hp
  obtain ⟨B,s,m,hR⟩ := (h.approximate hw ha hq).exists
  obtain ⟨R,b,_,_,hJ⟩ := hR.exists
  obtain ⟨J,A,D,hD,a,hk⟩ := hJ.exists
  refine ⟨α,D,b,ha,hD,hk.frequently.mono ?_⟩
  intro k hn
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hn
  have hex : ∀ n : ℕ, ∃ I : Interval, I.1 < I.2 ∧
      (n₀ ≤ n → points I ⊆ points (b.ends (x n).i) ∧
        ∀ z ∈ points I, NearDyadic φ W k D α (x n) z) := by
    intro n
    by_cases hn' : n₀ ≤ n
    · obtain ⟨p,hp,_,hnear⟩ := h₀ n hn'
      let v := p.plan A
      let S : Strips v.B v.F v.I v.k := hp.strips
      let I := nested v.B v.F v.I v.k
      have hI : Admissible v.B v.F v.I v.k I := S.admissible _ le_rfl
      have hlt : I.1 < I.2 := by
        apply hI.band.ordered.lt_of_ne
        intro he
        have hleft := hI.band.left
        rw [he,hI.band.right] at hleft
        linarith only [hleft,S.pos]
      exact ⟨I,hlt,fun _ => ⟨hI.sub,fun z hz => hnear z
        ⟨hI.sub hz,fun j hj => hI.earlier j hj z hz⟩⟩⟩
    exact ⟨(0,1),zero_lt_one,fun h => False.elim (hn' h)⟩
  choose I hI hI' using hex
  have he := (eventually_ge_atTop n₀).mono hI'
  exact ⟨I,hI,compact_dyadic hw I k ha (he.mono fun _ h => h.2),he⟩

end Critical.Trajectory.Chart
