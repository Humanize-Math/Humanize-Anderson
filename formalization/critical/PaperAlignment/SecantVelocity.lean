import PaperAlignment.LinearTable
import PaperAlignment.MeasuredArc

/-! Integrate the velocities with a fixed reading matrix. An equality of
the measured derivative with the terminal tangent suffices almost everywhere. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace Interval NNReal
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ ε C : ℝ} {a m L J : Kinetic} {b : Table Ω} {w y : Fast}
  {X Y : ℝ → Grid 4 → Ω → ℝ} {v : ℝ}

open Table

def VerifiedFlow (μ : Measure Ω) (a m : Kinetic) (z : Fast)
    (v : ℝ) (J : Kinetic) (N W K δ D ξ : ℝ) : Prop :=
  ∃ (b : Table Ω) (X Y : ℝ → Grid 4 → Ω → ℝ) (L : Kinetic) (w y : Fast),
    z = b.response μ N a m ∧ Valid b a ∧
    Nonempty (Segment (b.fields a m) X (b.velocities a m) Y) ∧
    Translated μ D N W ξ a m (b.fields a m) X (b.velocities a m) Y ∧
    (0 < W → Nonempty (Checks b μ a L w y W K N (N^(-δ)))) ∧
    (0 < W → N • tangent w y = Secant.normalize N v J)

theorem VerifiedFlow.bound {z : Fast} (hf : VerifiedFlow μ a m z v J N W K δ D ξ)
    (hc : Control D C) (hN : 1 ≤ N) (hw : W = Secant.weight N v J)
    (hξ : 2*ξ+δ ≤ ε) (ha : ‖m-a‖ ≤ 2*N^(-ε)) (hk : 0 < K) (hδ : 0 < δ) :
    ‖z - Secant.normalize N v J‖ ≤ (2*price C D + 3*K + loss K)*N^(-δ)*W := by
  obtain ⟨b,X,Y,L,w,y,rfl,hb,⟨hd⟩,hm,h,hw'⟩ := hf
  have hn := zero_lt_one.trans_le hN
  have hw₀ : 0 ≤ W := by rw [hw,Secant.weight]; positivity
  have he := hm.change hn hd
  simp only [Table.fields,Table.velocities,segmentAt,sub_zero,one_smul,sub_self,zero_smul,add_zero,
    show m + (a-m) = a by abel] at he
  have ht : AtAnchor (b.response μ N a a) (Secant.normalize N v J) W K N (N^(-δ)) := by
    rcases hw₀.eq_or_lt with hz | hz
    · simpa only [one_smul] using (degenerate (K := K) (ε := N^(-δ)) (r := 1)
        he hn (hw.trans (one_mul _).symm) hz.symm)
    exact ((h hz).some.linearized hb hn hz).some.anchor hn hw₀ (hw' hz)
  exact he.linear hc hN hw₀ hξ ha hk hδ ht

variable {f : ℝ → Fast}

def FlowPiece (μ : Measure Ω) (a m : Kinetic) (f : ℝ → Fast)
    (v : ℝ) (J : Kinetic) (N K δ D ξ : ℝ) : Prop :=
  (∃ H : ℝ≥0, LipschitzOnWith H f (Icc 0 1)) ∧
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      VerifiedFlow μ a m (deriv f t) v J N (Secant.weight N v J) K δ D ξ

theorem FlowPiece.bound (h : FlowPiece μ a m f v J N K δ D ξ)
    (hc : Control D C) (hN : 1 ≤ N) (hξ : 2*ξ+δ ≤ ε)
    (ha : ‖m-a‖ ≤ 2*N^(-ε)) (hk : 0 < K) (hδ : 0 < δ) :
    ∃ g : ℝ → Fast, (∀ t ∈ Icc (0:ℝ) 1, g t = f t) ∧
      Secant.Piece g (Secant.normalize N v J)
        ((2*price C D + 3*K + loss K)*N^(-δ)*Secant.weight N v J) := by
  obtain ⟨⟨H,hH⟩,hd⟩ := h
  let g := fun t => f (Secant.Mass.clamp 0 1 t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t = f t := by
    unfold g
    rw [Secant.Mass.clamp_id ht]
  have hl : LipschitzWith 1 (Secant.Mass.clamp 0 1) :=
    (LipschitzWith.id.max_const (0:ℝ)).min_const 1
  have hf : LipschitzWith H g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hw := hl.dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at hw
    exact (hH.dist_le_mul _ (Secant.Mass.clamp_mem zero_le_one x) _
      (Secant.Mass.clamp_mem zero_le_one y)).trans (mul_le_mul_of_nonneg_left hw H.property)
  refine ⟨g,he,hf.continuous,⟨H,hf.lipschitzOnWith⟩,deriv g,
    hf.ae_differentiableAt_real.mono (fun _ hh => hh.hasDerivAt),?_⟩
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hd,hne] with t ht hn
  intro hi
  rw [uIoc_of_le zero_le_one] at hi
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.lt_of_ne hn⟩
  have hv : g =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u hu'
    exact he _ (Ioo_subset_Icc_self hu')
  rw [hv.deriv_eq]
  exact (ht hu).bound hc hN rfl hξ ha hk hδ

end Critical.LinearFlow.Meter
