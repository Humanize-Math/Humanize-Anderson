import Critical.ShortCubicLink

/-! Exact identification of the two three-legged fields produced by
a binary split. All six surviving singleton placements are retained. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}


local instance (priority := 2000) diagonalDecEq : DecidableEq (Fin 3) := Classical.decEq _
abbrev Vertices := Ends (Fin 3)
abbrev Face (S : Finset (Fin 3)) := Option ({j : Fin 3 // j ∈ S} × Bool)

def leaves (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) (u : UnitTorus) :=
  wick x (p (q,b)) u * ∏ j ∈ S, wick x (p (j,false)) u * wick x (p (j,true)) u

def pins (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) : Face S → UnitTorus
  | none => p (q,b)
  | some (j,c) => p (j.1,c)

theorem leaves_cont (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) :
    Continuous (leaves x p q b S) := by
  have hc (i) : Continuous (wick x (p i)) :=
    leg_cont (peeling x) (some (p i))
  exact (hc (q,b)).mul (continuous_finset_prod S fun j _ => (hc (j,false)).mul (hc (j,true)))

def tip (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) : UnitTorusL2 :=
  ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ
    ⟨leaves x p q b S,leaves_cont _ _ _ _ _⟩

theorem tip_ae (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) :
    ⇑(tip x p q b S) =ᵐ[(volume : Measure UnitTorus)] leaves x p q b S :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    ⟨leaves x p q b S,leaves_cont _ _ _ _ _⟩

theorem leaves_real (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3))
    (u : UnitTorus) : conj (leaves x p q b S u) = leaves x p q b S u := by
  simp only [leaves,map_mul,map_prod,wick_real]

theorem tip_inner (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3))
    (v : UnitTorus) :
    wilsonFullHeatDiagonal (radiusTime x/16) (unoptionEndpoints (pins p q b S,v)) =
      ⟪halfWave x v,tip x p q b S⟫_ℂ := by
  rw [wilsonFullHeatDiagonal,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tip_ae x p q b S,eventuallyEq_physicalHeatVector (peeling x) v] with u hu hv
  rw [halfWave,hu,hv,RCLike.inner_apply]
  rw [Fintype.prod_option]
  unfold Face
  rw [Fintype.prod_option,Fintype.prod_prod_type]
  change wick x v u * (wick x (p (q,b)) u *
    ∏ j : {i : Fin 3 // i ∈ S}, ∏ c : Bool, wick x (p (j.1,c)) u) =
    leaves x p q b S u * conj (wick x v u)
  rw [wick_real,mul_comm (wick x v u),leaves]
  simp only [Fintype.prod_bool]
  simp_rw [mul_comm (wick x (p (_,true)) u)]
  apply congrArg (· * wick x v u)
  exact congrArg (wick x (p (q,b)) u * ·)
    (Finset.prod_attach S (fun j => wick x (p (j,false)) u * wick x (p (j,true)) u))

theorem tip_left (x : ℝ) (p : Vertices) (q : Fin 3) (b : Bool) (S : Finset (Fin 3))
    (v : UnitTorus) :
    wilsonFullHeatDiagonal (radiusTime x/16) (unoptionEndpoints (pins p q b S,v)) =
      ⟪tip x p q b S,halfWave x v⟫_ℂ := by
  rw [tip_inner,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tip_ae x p q b S,eventuallyEq_physicalHeatVector (peeling x) v] with u hu hv
  rw [halfWave,hu,hv,RCLike.inner_apply,RCLike.inner_apply]
  change leaves x p q b S u * conj (wick x v u) = wick x v u * conj (leaves x p q b S u)
  rw [wick_real,leaves_real,mul_comm]

theorem diagonal_split (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (x : ℝ) (p : Vertices) (q : Fin 3) (S : WilsonEndpointSplit q) (c : ℂ) :
    physicalThirdDiagonalTerm (radiusTime x/16) (joiner a x) c q S p =
      if S.1.card = 1 then c^2 * ⟪tip x p q false S.1,
        connector a x (tip x p q true (hierarchyRemaining q \ S.1))⟫_ℂ else 0 := by
  rw [physicalThirdDiagonalTerm]
  split
  · rw [← half_resolve hG ha,← integral_const_mul,endpointBinarySource]
    apply integral_congr_ae
    filter_upwards with u
    let A := S.1
    let B := hierarchyRemaining q \ S.1
    let e := binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)
    have hl : (p ∘ e) ∘ Sum.inl = pins p q false A := by
      funext i; rcases i with _|⟨j,b⟩ <;> rfl
    have hr : (p ∘ e) ∘ Sum.inr = pins p q true B := by
      funext i; rcases i with _|⟨j,b⟩ <;> rfl
    dsimp only [e,A,B] at hl hr
    rw [hl,hr,tip_left,tip_inner]
    ring
  · rfl

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
