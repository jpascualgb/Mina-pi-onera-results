[Índice](../../../README.es.md) · [English](paper.en.md) / Español

# Al menos tres eliminaciones adicionales en el caso de 81 vértices

**Pascual · Mina π-onera**  
Nota de investigación 002 · [Erdős 85](https://www.erdosproblems.com/85) · Resultado parcial

## Enunciado

Sea G un grafo simple no dirigido de 81 vértices con grado mínimo al menos 9 y sin ciclos de cuatro, incluso con cuerdas. Eliminamos un vértice v de grado exactamente 9. Sea F cualquier grafo simple sobre los 80 vértices restantes con grado mínimo al menos 9 y sin ciclos de cuatro. Llamamos D al número de aristas de G−v ausentes en F. Se permite añadir cualquier arista compatible con estas hipótesis.

**Entonces D ≥ 3.** Quedan excluidas las reparaciones que eliminen como máximo dos aristas adicionales. Las nueve aristas incidentes en v quedan fuera de D. Siguen sin determinarse aquí la existencia de G o de F, la optimalidad de la cota y la monotonía eventual del problema 85 de Erdős.

## Demostración

Sea S el conjunto de los nueve vecinos de v y T el de los otros 71 vértices. Para x en S, sea Bₓ el conjunto de sus vecinos en T en el grafo G. Llamamos q al número de vértices de S de grado 9 en G. Llamaremos altos a los 9−q restantes. Como en la [nota 001](../001/paper.es.md), el recuento de recorridos de dos pasos sin retroceso inmediato acota los grados de G por 10 y obliga a que F sea 9-regular. Los bloques Bₓ son disjuntos, G[S] consta de parejas y posibles vértices aislados y cada bloque mide 7 u 8. En efecto, cada elemento tiene al menos ocho vecinos en T y dos elementos de un bloque no pueden compartir ningún vecino en T. Así, 8|Bₓ| ≤ 71. Cada vértice alto tiene pareja en G[S] y su bloque mide 8.

**Capacidad.** Sea e(x,y) el número de aristas orientadas de Bₓ a Bᵧ en G. Definimos ℓ(x,y) = |Bᵧ| − e(x,y). Para cada x, la suma de ℓ(x,y) sobre cualquier subconjunto de S es a lo sumo 71 − 8|Bₓ|. Cada término cuenta los puntos de Bᵧ que Bₓ no alcanza en un paso. Los bloques de dos vértices emparejados x,z no tienen aristas entre sí. Para dos vértices distintos x,y que no forman pareja hay al menos una arista entre sus bloques por la obstrucción local de la nota 001.

**Coste.** Supongamos D ≤ 2. Sea b el grafo de las aristas eliminadas entre los vértices supervivientes. Asignamos a x el peso

    w(x) = 2 deg_b(x,T) + deg_b(x,S) + ∑_{i ∈ Bₓ} deg_b(i,T).

Por disjunción de los bloques, la suma de los pesos no supera 2D. Para cada arista xy añadida dentro de S,

    2e(x,y) ≤ w(x) + w(y).

Cada arista ij entre ambos bloques da un camino x–i–j–y que se debe interrumpir. Fijados x,y, estos caminos son disjuntos en aristas por la unicidad del vecino común cuando existe. Eliminar una arista exterior aporta dos unidades en su extremo de S. Eliminar la central aporta una en cada bloque. Por tanto, e(x,y) ≤ 2.

**Las aristas añadidas dentro de S forman un emparejamiento.** Si se añadieran xy y xz, las dos pérdidas en x sumarían al menos 10. Un bloque de tamaño 8 solo puede dejar sin alcanzar siete puntos. Si el bloque mide 7, el bloque de la pareja de x ya consume al menos siete de las 15 omisiones posibles. Ambos casos son imposibles. Un vértice alto ni siquiera puede ser extremo de una arista añadida dentro de S, pues su pareja ya consume al menos siete omisiones y una adición exigiría al menos cinco más.

**Coste adicional.** Marcamos x si tiene una pareja alta z. Si se añade xy dentro de S y x está marcado, e(x,y) ≥ 2. En efecto, Bₓ mide 7 porque tener una pareja alta obliga a x a tener grado 9. El bloque Bₓ deja sin alcanzar los ocho puntos de B_z y al menos uno propio por la paridad de la suma de grados internos y el grado interno máximo uno. Quedan como máximo seis omisiones. Si Bᵧ mide 8, ya basta. Si mide 7, elegimos un vértice aislado de G[S], que existe por paridad. Su bloque tiene tamaño 8 y Bₓ deja sin alcanzar al menos uno de sus puntos. Solo quedan cinco omisiones para Bᵧ.

Sea E el doble del número de aristas añadidas dentro de S. El emparejamiento consume por tanto al menos E unidades de peso más una por cada extremo marcado. Cada vértice alto de peso positivo aporta por separado al menos una unidad. Si x es alto de peso cero, su pareja y debe recibir una arista nueva dentro de S. En caso contrario, y necesita una arista nueva yu hacia T para recuperar su grado. Como u está fuera de Bᵧ y Bₓ solo deja sin alcanzar los siete puntos de Bᵧ, existe un i en Bₓ adyacente a u. Por ser cero el peso de x, las aristas yx, xi, iu sobreviven y aparece un ciclo de cuatro. Los vértices altos de peso cero tienen parejas marcadas distintas. Por tanto,

    E + 9 − q ≤ 2D.

Finalmente, deben cubrirse los q déficits de grado en S. Cada nueva arista de S a T consume una incidencia de eliminación en T porque F es 9-regular y los grados originales en T eran al menos 9. Así, q ≤ E + 2D. Al combinar ambas desigualdades obtenemos 9 ≤ 4D, contradicción con D ≤ 2.

## Alcance, referencias y reproducción

La [nota 001](../001/paper.es.md) contiene la cota anterior de dos eliminaciones y los antecedentes. [Walters y colaboradores](https://github.com/rjwalters/lean-genius/commit/2d48a5307e) estudian una reparación limitada a los vecinos en una construcción de polaridad binaria. Nuestro enunciado permite cambios en cualquier parte del grafo superviviente. Véase también la [discusión sobre la extensión de ejemplos](https://github.com/rjwalters/lean-genius/issues/43623). La prioridad y la revisión humana independiente siguen pendientes.

[Mine.threeDeletions](lean/Three.lean) utiliza Original de Theorems.lean y Free de Blocks.lean. Ejecutar desde el directorio de esta nota con Python 3 y las herramientas oficiales de Lean 4.35.0.

    python lean/verificar.py /ruta/a/lean-4.35.0/bin

[Registro de verificación](lean/verificacion.txt) · [Manifiesto](verification.json). Ambos comprobadores usan el núcleo de Lean.

Pascual dirigió el proyecto. Astra, Terra y Luna aportaron argumentos, críticas y bibliografía. Astra también propuso un recuento alternativo para 81 vértices. Codex desarrolló la prueba mediante pesos, la formalizó y redactó ambas versiones. Investigación asistida por IA.
