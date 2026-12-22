import Critical.LocalUpperMixed
import Critical.LocalUpperDistance
import Critical.DecayMatrixCost

/-! Independent upper events at a fixed multiple of the larger radius.
This includes distinct layers, and costs neither the number of earlier
insertions nor the size of the original testing window. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open scoped Topology
namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

structure UpperEvents (K : ℝ) where
  larger : ∀ j, Fin (r.tiles j).n → Set (Space Ω)
  measurable : ∀ j p, MeasurableSet (larger j p)
  contains : ∀ j < r.k, ∀ p, m.active W φ i r B c d a hn j p ⊆ larger j p
  relaxed : ∀ j < r.k, ∀ p, larger j p ⊆ m.loose W φ i r B c d a hn j ((r.tiles j).center p)
  independent : ∀ j < r.k, ∀ l < r.k, ∀ (p : Fin (r.tiles j).n) (q : Fin (r.tiles l).n),
    K*Real.sqrt (r.t (max j l+1)) < dist ((r.tiles j).center p) ((r.tiles l).center q) →
    IndepSet (larger j p) (larger l q) (supply P)

theorem UpperEvents.joint {m : Method s} {i : Cutoff} {r : Mesh s N τ}
    {B c K : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol} {hn : 0 < n}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    (z : m.UpperEvents W φ i r B c d a hn K) {j l : ℕ} (hj : j < r.k) (hl : l < r.k)
    (p : Fin (r.tiles j).n) (q : Fin (r.tiles l).n)
    (hd : K*Real.sqrt (r.t (max j l+1)) < dist ((r.tiles j).center p) ((r.tiles l).center q)) :
    (supply P).real (m.active W φ i r B c d a hn j p ∩ m.active W φ i r B c d a hn l q) ≤
      (supply P).real (m.loose W φ i r B c d a hn j ((r.tiles j).center p)) *
      (supply P).real (m.loose W φ i r B c d a hn l ((r.tiles l).center q)) := by
  refine (measureReal_mono (Set.inter_subset_inter
    (z.contains j hj p) (z.contains l hl q))).trans ?_
  rw [Measure.real,(z.independent j hj l hl p q hd).measure_inter_eq_mul,ENNReal.toReal_mul]
  exact mul_le_mul (measureReal_mono (z.relaxed j hj p))
    (measureReal_mono (z.relaxed l hl q)) measureReal_nonneg measureReal_nonneg

theorem upper_events {L B : ℝ} (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (r : Mesh s N (micro L B i)) (c : ℝ) (d : Kinetic)
        {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      |c-1| ≤ L/i.ε^2 → d.D = (matrixKinetic G hG).D → Seed.Principal d →
      Nonempty (m.UpperEvents W φ i r B c d (matrixHeat G hG) hn K) := by
  obtain ⟨b,K,hb',hs⟩ := h
  obtain ⟨α,D,hα,_,hc⟩ := Decay.matrix_cost
  obtain ⟨U,hU,hu⟩ := m.physical_stability K hα hb' D
  obtain ⟨T,ht⟩ := s.good
  have hπ : ∀ᶠ w : ℝ in 𝓝[>] 0, 2*Real.pi*w ≤ 1 := by
    have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/(2*Real.pi) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hh] with w hw
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hw).le
  refine ⟨4*U+m.separation φ L B,add_pos (by positivity) (m.separation_pos φ L B),?_⟩
  filter_upwards [eventually_ge_atTop T,fits s m.width.B,meshes hs s,meshes hπ s]
    with N hN hfit hv hw i hi r c d G hG hn hm hg hp
  have hz := hu i r d hG hn (hfit i hi) (ht N hN i hi) hl hb hm hg hp
    (fun k hk f hf => by
      obtain ⟨H,hH,rfl⟩ := hf.matrix
      exact hc hH (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hk⟩) (hw r k hk)) (hv r)
  let a := matrixHeat G hG
  let majorAt (j : ℕ) (p : Fin (r.tiles j).n) := m.major W φ i r B c d a hn j
    ((r.tiles j).center p) (U*Real.sqrt (r.t (j+1)))
  have hR (j : ℕ) : 0 < U*Real.sqrt (r.t (j+1)) := mul_pos hU (Real.sqrt_pos.mpr (r.pos _))
  refine ⟨⟨majorAt,?_,?_,?_,?_⟩⟩
  · exact fun j p => m.major_measurable W φ i r B c d a hn j _ _
  · exact fun j hj p => m.active_major W φ i r B c d a hn j p (hR j) (hz j hj _)
  · exact fun j hj p => m.major_loose W φ i r B c d a hn j (hR j) (hz j hj _)
  · intro j hj l hll p q hdist
    exact m.mixed_independent W φ i B c d a hn hl hb hU r hj hll _ _ hdist

end Method
end Critical.Shield
